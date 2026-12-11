/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.FourColor.Reducibility.ConvNet
public import MathlibExt.Combinatorics.FourColor.Reducibility.Trace3
public import MathlibExt.Combinatorics.FourColor.CfContract
public meta import Lean.Elab.Term

/-!
# The bit-parallel Kempe closure check

Given the base-3 sets of ring traces of a configuration's colourings and of its contract
colourings, the check computes a Kempe-closed under-approximation of the Kempe co-closure of
the configuration's ring traces (G. Gonthier's formal proof of the four colour theorem,
math-comp/fourcolor, files `kempetree.v` and `cfreducible.v`, computed differently) and tests
that it contains every contract trace.

A *coverage pass* works in the packed layout (see `ConvNet`): for each number `k` of non-`c1`
edges, a trace is covered when, for every non-crossing perfect matching of its `k` non-`c1`
edges (a chromogram with skip colour `c1`), the coset of traces obtained by swapping `c2` and
`c3` on any set of chords meets the current set. All skip sets with the same `k` are handled at
once by masked shifts on the local colour bits. The pass is followed by closure under colour
permutations, done digitwise in the base-3 layout.

## Main definitions

* `MetaMathlibExt.FourColor.Kempe.pass`: one coverage pass on the packed layout.
* `MetaMathlibExt.FourColor.Kempe.orbit`: closure under colour permutations, base-3 layout.
* `MetaMathlibExt.FourColor.Kempe.closure`: alternate passes and permutation closures until the
  contract traces are covered (or nothing changes).
* `MetaMathlibExt.FourColor.checkConfig`: the reducibility check of a configuration.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

namespace Kempe

open Trace3 ConvNet

/-- Local-bit masks of a packed group of width `w`: bit `s` of the in-slot index is set. -/
def lmask (w s : ℕ) : ℕ := periodic w (2 * 2 ^ s) ((2 ^ 2 ^ s - 1) <<< 2 ^ s)

/-- Toggle in-slot bit `s` (mask `m`, distance `h = 2^s`). -/
def tog (m h x : ℕ) : ℕ :=
  let hi := x &&& m
  (hi >>> h) ||| ((x ^^^ hi) <<< h)

/-- **Chord closure** on a packed group with `k` local edges (the colour bit of the last edge
is implicit): `x` or its image under swapping `c2`/`c3` on edges `p` and `q`. -/
def chord (w k p q x : ℕ) : ℕ :=
  if q + 1 = k then x ||| tog (lmask w p) (2 ^ p) x
  else x ||| tog (lmask w q) (2 ^ q) (tog (lmask w p) (2 ^ p) x)

/-- **Matching programs**: run a straight-line program over a stack of vectors: instruction `0`
duplicates the top, `1` intersects the top into the accumulator and pops it, `2` pops, and
`3 + 16 p + q` applies the chord closure `(p, q)` to the top. -/
def run (w k : ℕ) : List ℕ → List ℕ → ℕ → ℕ
  | [], _, acc => acc
  | i :: is, st, acc =>
    match i, st with
    | 0, x :: st' => run w k is (x :: x :: st') acc
    | 1, x :: st' => run w k is st' (acc &&& x)
    | 2, _ :: st' => run w k is st' acc
    | c + 3, x :: st' => run w k is (chord w k (c / 16) (c % 16) x :: st') acc
    | _, _ => run w k is st acc

end Kempe

namespace KempeMeta

open Lean Elab Term Meta

/-- The shared-prefix program enumerating the non-crossing perfect matchings of `[0, k)`. -/
meta partial def trieProg (k : ℕ) : List ℕ :=
  let rec visit (stack : List (List ℕ)) : List ℕ :=
    match stack with
    | [] => [1]
    | [] :: rest => visit rest
    | (p :: seg) :: rest => Id.run do
      let mut out : List ℕ := []
      let mut j := 0
      for q in seg do
        if j % 2 = 0 then
          out := out ++ [0, 3 + 16 * p + q] ++ visit (seg.take j :: seg.drop (j + 1) :: rest)
        j := j + 1
      return out ++ [2]
  visit [List.range k]

/-- `trie_prog% k` elaborates to the matching program for `k` local edges. -/
syntax (name := trieProgStx) "trie_prog%" num : term

/-- Elaborator for `trie_prog%`. -/
@[term_elab trieProgStx] meta def elabTrieProg : TermElab := fun stx _ => do
  let k := stx[1].isNatLit?.getD 0
  let mut e := mkApp (mkConst ``List.nil [0]) (mkConst ``Nat)
  for i in (trieProg k).reverse do
    e := mkApp3 (mkConst ``List.cons [0]) (mkConst ``Nat) (mkRawNatLit i) e
  return e

end KempeMeta

namespace Kempe

open Trace3 ConvNet

/-- The matching program for `k` local edges, `k ∈ {2, 4, …, 14}`. -/
def prog : ℕ → List ℕ
  | 2 => trie_prog% 2
  | 4 => trie_prog% 4
  | 6 => trie_prog% 6
  | 8 => trie_prog% 8
  | 10 => trie_prog% 10
  | 12 => trie_prog% 12
  | 14 => trie_prog% 14
  | _ => []

/-- **Coverage pass** on the packed layout of a ring of size `n`: each group `k ≥ 2` is
replaced by the intersection, over all matchings, of its chord closures (which contains the
group); the group `k = 0` is kept. -/
def pass (n x : ℕ) : ℕ :=
  (List.range (n / 2)).foldl (fun acc j =>
    let k := 2 * (j + 1)
    let w := groupWidth n k
    let off := groupOffset n k
    let g := (x >>> off) &&& (2 ^ w - 1)
    acc ||| (run w k (prog k) [g] (2 ^ w - 1) <<< off)) (x &&& (2 ^ groupWidth n 0 - 1))

/-- Swap the colours with digits `a` and `b` (`a < b`) in every position of a base-3 set over
`D` digits. -/
def swapColors (D a b x : ℕ) : ℕ :=
  (List.range D).foldl (fun x q =>
    let ma := dmask D q a
    let mb := dmask D q b
    let xa := x &&& ma
    let xb := x &&& mb
    (x ^^^ xa ^^^ xb) ||| (xa <<< ((b - a) * 3 ^ q)) ||| (xb >>> ((b - a) * 3 ^ q))) x

/-- **Colour-permutation closure** of a base-3 set over `D` digits: alternate unions with the
images under the swaps `c1 ↔ c2` and `c1 ↔ c3`, which generate all colour permutations in three
steps. -/
def orbit (D x : ℕ) : ℕ :=
  let x₁ := x ||| swapColors D 0 1 x
  let x₂ := x₁ ||| swapColors D 0 2 x₁
  x₂ ||| swapColors D 0 1 x₂

/-- **The Kempe closure loop** for a ring of size `n` with conversion network `net`: from the
packed set `r`, alternate a coverage pass and a colour-permutation closure (in base 3) until
the base-3 contract set `c` is covered (`true`) or nothing changes or the fuel runs out
(`false`). -/
def closure (n : ℕ) (net : List (ℕ × ℕ)) (c : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, r =>
    let b := orbit (n - 1) (applyInv net (pass n r))
    if c &&& b = c then true
    else
      let r' := apply net b
      if r' = r then false else closure n net c fuel r'

/-- Forget the last position of a canonical base-3 trace set over `n` digits (its colour is
determined by the others for zero-sum traces): the union of the three thirds. -/
def dropLast (n v : ℕ) : ℕ :=
  let w := 3 ^ (n - 1)
  (v &&& (2 ^ w - 1)) ||| ((v >>> w) &&& (2 ^ w - 1)) ||| (v >>> (2 * w))

end Kempe

end MetaMathlibExt.FourColor
