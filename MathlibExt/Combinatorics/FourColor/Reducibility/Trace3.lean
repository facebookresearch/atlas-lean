/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.FourColor.CfMap

/-!
# Bit-parallel ring trace sets

Sets of ring edge traces are stored as bitsets over base-3 trace indices: a trace
`[e₀, …, e_{r-1}]` with colours in `{c1, c2, c3}` is stored at bit `∑ dᵢ 3^{π i}`, where
`dᵢ ∈ {0, 1, 2}` encodes `eᵢ ∈ {c1, c2, c3}` and `π` maps ring positions to base-3 digits. Each
step of a configuration construction program (G. Gonthier's formal proof of the four colour
theorem, math-comp/fourcolor, file `cfcolor.v`, functional `cpcolor1`) transforms the set of ring
traces with a few masked shifts; rotations only update the position-to-digit map `π`.

## Main definitions

* `MetaMathlibExt.FourColor.Trace3.St`: a trace set with its position-to-digit map.
* `MetaMathlibExt.FourColor.Trace3.step`: one construction step on trace sets.
* `MetaMathlibExt.FourColor.Trace3.ofProg`: the canonical trace set of the colourings of the map
  built by a program.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

namespace Trace3

/-- **Periodic masks**: `periodic w p pat` repeats the `p`-bit pattern `pat` over `w` bits
(`w` a multiple of `p`): `pat * ((2 ^ w - 1) / (2 ^ p - 1))`. -/
def periodic (w p pat : ℕ) : ℕ := pat * ((2 ^ w - 1) / (2 ^ p - 1))

/-- **Digit masks**: over `D` base-3 digits, the bits whose index has digit `q` equal to `v`:
the periodic mask of period `3 ^ (q + 1)` with the block `[v 3^q, (v + 1) 3^q)` set. -/
def dmask (D q v : ℕ) : ℕ := periodic (3 ^ D) (3 ^ (q + 1)) ((2 ^ 3 ^ q - 1) <<< (v * 3 ^ q))

/-- **Signed shifts**: `shiftBy x up down` is `x * 2 ^ up / 2 ^ down` computed as one shift by
the difference `up - down` (left) or `down - up` (right). -/
def shiftBy (x up down : ℕ) : ℕ := if down ≤ up then x <<< (up - down) else x >>> (down - up)

/-- **Klein sum of digits**: digits `d ∈ {0, 1, 2}` stand for `c1, c2, c3`, i.e. `d + 1` in the
Klein four-group encoding; `ksum a b = ((a + 1) xor (b + 1)) - 1`. -/
def ksum (a b : ℕ) : ℕ := ((a + 1) ^^^ (b + 1)) - 1

/-- **Trace sets**: a bitset `vec` over `D` base-3 digits and the list `pi` mapping each ring
position to its digit. -/
structure St where
  /-- The bitset of trace indices. -/
  vec : ℕ
  /-- Ring position `i` is stored in digit `pi[i]`. -/
  pi : List ℕ
  /-- Number of digits. -/
  D : ℕ
  deriving Repr

/-- The trace set of the base map of construction programs (Gonthier's `cpmap0`): the traces
`[c, c]` for `c ∈ {c1, c2, c3}`. -/
def init : St := ⟨1 + 2 ^ 4 + 2 ^ 8, [0, 1], 2⟩

/-- Entries of `vec` (over `D` digits) whose digit `q` is `a` and digit `t` is `b`. -/
def sel2 (D vec q a t b : ℕ) : ℕ := vec &&& dmask D q a &&& dmask D t b

/-- **Digit swaps**: exchange the values of digits `q` and `t` in every index. -/
def swapDigits (D vec q t : ℕ) : ℕ :=
  [0, 1, 2].foldl (fun acc a => [0, 1, 2].foldl (fun acc b =>
    acc ||| shiftBy (sel2 D vec q a t b) (b * 3 ^ q + a * 3 ^ t) (a * 3 ^ q + b * 3 ^ t)) acc) 0

/-- Relabel digit `old` as digit `new` in the position map. -/
def relabel (pi : List ℕ) (old new : ℕ) : List ℕ := pi.map fun d => if d = old then new else d

/-- **Removing a dead digit**: if every index has digit `q` equal to `0`, swap it with the top
digit `D - 1` and drop it. -/
def dropDigit (s : St) (q : ℕ) : St :=
  let t := s.D - 1
  if q = t then ⟨s.vec, s.pi, t⟩
  else ⟨swapDigits s.D s.vec q t, relabel s.pi t q, t⟩

/-- **The `Y` step** (Gonthier's `cpcolor1 CpY`): a trace `e₁ :: et` becomes `[e₂, e₃] ++ et`
and `[e₃, e₂] ++ et`, where `e₂ = e231 e₁` and `e₃ = e312 e₁`; the new position takes a new
top digit. -/
def stepY (s : St) : St :=
  match s.pi with
  | q0 :: rest =>
    let D := s.D
    let v := [0, 1, 2].foldl (fun acc e1 =>
      let x := s.vec &&& dmask D q0 e1
      let e2 := (e1 + 1) % 3
      let e3 := (e1 + 2) % 3
      acc ||| shiftBy x (e2 * 3 ^ q0 + e3 * 3 ^ D) (e1 * 3 ^ q0)
        ||| shiftBy x (e3 * 3 ^ q0 + e2 * 3 ^ D) (e1 * 3 ^ q0)) 0
    ⟨v, q0 :: D :: rest, D + 1⟩
  | [] => ⟨0, [], s.D⟩

/-- **The `H` step** (Gonthier's `cpcolor1 CpH`): a trace `[e₁, e₂] ++ et` becomes
`[c, c] ++ et` for both colours `c ≠ e₁` when `e₁ = e₂`, and `[e₂, e₁] ++ et` otherwise. -/
def stepH (s : St) : St :=
  match s.pi with
  | q0 :: q1 :: rest =>
    let D := s.D
    let v := [0, 1, 2].foldl (fun acc e1 => [0, 1, 2].foldl (fun acc e2 =>
      let x := sel2 D s.vec q0 e1 q1 e2
      if e1 = e2 then
        let c := (e1 + 1) % 3
        let c' := (e1 + 2) % 3
        acc ||| shiftBy x (c * 3 ^ q0 + c * 3 ^ q1) (e1 * 3 ^ q0 + e1 * 3 ^ q1)
          ||| shiftBy x (c' * 3 ^ q0 + c' * 3 ^ q1) (e1 * 3 ^ q0 + e1 * 3 ^ q1)
      else acc ||| shiftBy x (e2 * 3 ^ q0 + e1 * 3 ^ q1) (e1 * 3 ^ q0 + e2 * 3 ^ q1)) acc) 0
    ⟨v, q0 :: q1 :: rest, D⟩
  | _ => ⟨0, s.pi, s.D⟩

/-- **The `U` step** (Gonthier's `cpcolor1 CpU`): `et` becomes `[c, c] ++ et` for every colour
`c`; the two new positions take two new top digits. -/
def stepU (s : St) : St :=
  let D := s.D
  let v := [0, 1, 2].foldl (fun acc c => acc ||| (s.vec <<< (c * 3 ^ D + c * 3 ^ (D + 1)))) 0
  ⟨v, D :: (D + 1) :: s.pi, D + 2⟩

/-- **The `K` step** (Gonthier's `cpcolor1 CpK`): `[e₁, e₂] ++ et` becomes `[e₁ + e₂] ++ et`
when `e₁ ≠ e₂` and disappears otherwise. -/
def stepK (s : St) : St :=
  match s.pi with
  | q0 :: q1 :: rest =>
    let D := s.D
    let v := [0, 1, 2].foldl (fun acc e1 => [0, 1, 2].foldl (fun acc e2 =>
      if e1 = e2 then acc
      else acc ||| shiftBy (sel2 D s.vec q0 e1 q1 e2) (ksum e1 e2 * 3 ^ q0)
        (e1 * 3 ^ q0 + e2 * 3 ^ q1)) acc) 0
    dropDigit ⟨v, q0 :: rest, D⟩ q1
  | _ => ⟨0, s.pi, s.D⟩

/-- **The `A` step** (Gonthier's `cpcolor1 CpA`): `[e₁, e₂] ++ et` becomes `et` (or stays
`[e₁, e₂]` when `et` is empty) when `e₁ = e₂`, and disappears otherwise. -/
def stepA (s : St) : St :=
  match s.pi with
  | [q0, q1] =>
    let D := s.D
    let v := [0, 1, 2].foldl (fun acc e => acc ||| sel2 D s.vec q0 e q1 e) 0
    ⟨v, [q0, q1], D⟩
  | q0 :: q1 :: rest =>
    let D := s.D
    let v := [0, 1, 2].foldl (fun acc e =>
      acc ||| shiftBy (sel2 D s.vec q0 e q1 e) 0 (e * 3 ^ q0 + e * 3 ^ q1)) 0
    let s' := dropDigit ⟨v, rest, D⟩ (max q0 q1)
    dropDigit s' (min q0 q1)
  | _ => ⟨0, s.pi, s.D⟩

/-- **One construction step** on trace sets (Gonthier's `cpcolor1`): rotations update the
position map (`rot`/`rotr`, the identity on overflow; `r'` on rings of size at most one gives
the empty set). -/
def step (s : St) : CpStep → St
  | .r n => ⟨s.vec, rot n s.pi, s.D⟩
  | .r' => if s.pi.length ≤ 1 then ⟨0, s.pi, s.D⟩ else ⟨s.vec, rotr 1 s.pi, s.D⟩
  | .y => stepY s
  | .h => stepH s
  | .u => stepU s
  | .k => stepK s
  | .a => stepA s

/-- **Canonical digit order**: swap digits so that ring position `i` is stored in digit `i`. -/
def canon (s : St) : St :=
  (List.range s.pi.length).foldl (fun s i =>
    match s.pi[i]? with
    | some d =>
      if d = i then s else ⟨swapDigits s.D s.vec i d, s.pi.map fun e =>
        if e = i then d else if e = d then i else e, s.D⟩
    | none => s) s

/-- **Trace set of a program**: run the steps of `cp` right to left from `init`, then put the
digits in canonical order. -/
def ofProg (cp : Cprog) : St := canon (cp.foldr (fun st s => step s st) init)

end Trace3

end MetaMathlibExt.FourColor
