/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.List.Permutation
public import MathlibExt.Computability.BinaryNatEncoding

/-!
# Median and closest permutation decisions

A row stores the interior of a framed permutation: a rearrangement of `1,…,n`.
The two fixed endpoints are not movable letters. Distances are specified by their
sublevel sets: for example, two rows are within `d` block interchanges precisely when
one can get from the first to the second in at most `d` legal moves. This finite
specification is not the parameterized algorithm.

Source: L. Cunha, I. Sau and U. Souza, *On the complexity of the median and closest
permutation problems*, arXiv:2311.17224 v1 (Sections 2–4), published as
doi:10.1186/s13015-024-00269-z. The four move metrics are the source's. The breakpoint
distance here counts the ordered consecutive pairs of the framed word `frame x` that are
missing from `frame y`; the source (Appendix B) instead counts the unordered consecutive pairs
of the interior, `|Adj(x) - Adj(y)|`, so the breakpoint metric is not the source's.
-/

@[expose] public section

namespace Cslib.Complexity.PermutationConsensus

open MetaMathlibExt.BitstringEncoding (bitDecode bitEncode)

/-- The four unit-cost exchanges of blocks, in one-line notation. -/
inductive Move where
  | swap | blockInterchange | transposition | shortBlock
  deriving DecidableEq, Repr

/-- Either count exchanges or count missing consecutive ordered pairs of the framed words
(`breakpoints`, which differs from the source's unordered interior count). -/
inductive Metric where
  | moves (kind : Move) | breakpoint
  deriving DecidableEq, Repr

/-- MEDIAN uses one total budget; CLOSEST gives the full budget to each row. -/
inductive Objective where
  | median | closest
  deriving DecidableEq, Repr

/-- The two outer sentinels of an interior word `x` are `0` and `x.length + 1`. -/
def frame (x : List ℕ) : List ℕ := 0 :: (x ++ [x.length + 1])

/-- The number of ordered consecutive pairs of `frame x` that are not ordered consecutive pairs
of `frame y`. This is not the breakpoint distance of Cunha, Sau and Souza (Appendix B), which
counts the unordered consecutive pairs of the interiors, `|Adj(x) - Adj(y)|`. -/
def breakpoints (x y : List ℕ) : ℕ :=
  let a := frame x
  let b := frame y
  let edges := b.zip b.tail
  ((a.zip a.tail).filter fun e => !edges.contains e).length

/-- Interior words obtainable by exactly one move. For cuts `i < j ≤ k < l`, exchange
`[i,j)` and `[k,l)`, leaving `[j,k)` between them. A transposition has no gap;
a short move additionally spans at most three letters. A swap has two singleton blocks
and may have a gap. None of the four operations reverses a block. -/
def neighbors (m : Move) (x : List ℕ) : List (List ℕ) := do
  let i ← List.range x.length
  let j ← List.range' (i + 1) (x.length - i)
  let k ← List.range' j (x.length + 1 - j)
  let l ← List.range' (k + 1) (x.length - k)
  let legal : Bool := match m with
    | .swap => j == i + 1 && l == k + 1
    | .blockInterchange => true
    | .transposition => j == k
    | .shortBlock => j == k && decide (l - i ≤ 3)
  if legal then
    pure (x.take i ++ (x.drop k).take (l - k) ++ (x.drop j).take (k - j) ++
      (x.drop i).take (j - i) ++ x.drop l)
  else []

/-- The distance from `x` to `y` is at most `t`. For a move metric this includes
zero moves, also when the upper bound is positive. -/
def within (m : Metric) (x y : List ℕ) (t : ℕ) : Bool :=
  match m, t with
  | .moves _, 0 => x == y
  | .moves kind, b + 1 =>
    x == y || (neighbors kind x).any (fun z => within (.moves kind) z y b)
  | .breakpoint, b => decide (breakpoints x y ≤ b)
termination_by structural t

/-- Test a proposed center `s`. For MEDIAN, `t` can be split into row budgets so that each row
is within its share of `s`: some `0 ≤ b ≤ t` puts the first row within `b` of `s` and the rest
fit with `t - b`. For CLOSEST, every row is within `t` of `s`. Repeated rows count
separately. -/
def fits (m : Metric) (o : Objective) (s : List ℕ) (rows : List (List ℕ)) (t : ℕ) : Bool :=
  match o, rows with
  | .median, [] => true
  | .median, x :: xs => (List.range (t + 1)).any fun b =>
      within m s x b && fits m .median s xs (t - b)
  | .closest, xs => xs.all fun x => within m s x t
termination_by structural rows

/-- The binary data are a list of rows and a natural threshold, using the canonical
self-delimiting list/product encodings and binary natural numbers. Negative thresholds
always have answer no; they can be represented by a malformed word. -/
abbrev Instance := List (List ℕ) × ℕ

/-- A nonempty family of permutations of the same `1,…,n`, where `n` is the
length of its first row. A single empty interior is valid in degree zero. -/
def wellFormed : List (List ℕ) → Bool
  | [] => false
  | a :: as => (a :: as).all fun x => decide (x.Perm (List.range' 1 a.length))

/-- Threshold decision on structured data. `some k` restricts the input to exactly
`k` rows; `none` imposes no further arity restriction. Search all permutations, not
just the input rows. -/
def accepts (m : Metric) (o : Objective) (arity : Option ℕ) (i : Instance) : Bool :=
  let rows := i.1
  let arityOK := match arity with
    | none => true
    | some k => rows.length == k
  wellFormed rows && arityOK &&
    (List.range' 1 (rows.headD []).length).permutations.any (fun s => fits m o s rows i.2)

/-- The language of binary instance codes; failed decoding and ill-formed instances
are rejected, including wrong arity for a fixed slice. -/
def language (m : Metric) (o : Objective) (arity : Option ℕ) :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun w =>
  match bitDecode (α := Instance) w with
  | none => false
  | some i => accepts m o arity i

@[simp] theorem language_encode (m : Metric) (o : Objective) (arity : Option ℕ) (i : Instance) :
    language m o arity (bitEncode i) = accepts m o arity i := by simp [language]

/-- A genuine optimizing permutation: it meets every threshold achievable by any
permutation on these rows. The center itself must have the correct degree. -/
def IsOptimal (m : Metric) (o : Objective) (s : List ℕ) (rows : List (List ℕ)) : Prop :=
  wellFormed rows = true ∧ s.Perm (List.range' 1 (rows.headD []).length) ∧
    ∀ t, accepts m o none (rows, t) = true → fits m o s rows t = true

/-- Separated union of two interiors. The fresh separator `p+1` is a real interior
letter of the union; translate every right-hand letter by `p+1`, not by `p`. -/
def separatedUnion (x y : List ℕ) : List ℕ :=
  x ++ ((x.length + 1) :: y.map (fun a => x.length + 1 + a))

@[simp] theorem length_separatedUnion (x y : List ℕ) :
    (separatedUnion x y).length = x.length + y.length + 1 := by
  simp [separatedUnion, Nat.add_assoc, Nat.add_comm]

/-- Reordering either component reorders the same alphabet of the separated union. -/
theorem separatedUnion_perm {x x' y y' : List ℕ} (hx : x.Perm x') (hy : y.Perm y') :
    (separatedUnion x y).Perm (separatedUnion x' y') := by
  unfold separatedUnion
  rw [hx.length_eq]
  exact hx.append (.cons _ (hy.map _))

private theorem shiftedInterval (offset start n : ℕ) :
    (List.range' start n).map (fun a => offset + a) = List.range' (offset + start) n := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih =>
    change (offset + start) :: (List.range' (start + 1) n).map _ =
      (offset + start) :: List.range' ((offset + start) + 1) n
    simp only [ih, Nat.add_assoc]

private theorem appendIntervals (s p q : ℕ) :
    List.range' s p ++ List.range' (s + p) q = List.range' s (p + q) := by
  induction p generalizing s with
  | zero => simp
  | succ p ih =>
    rw [Nat.succ_add]
    change s :: (List.range' (s + 1) p ++ List.range' (s + (p + 1)) q) =
      s :: List.range' (s + 1) (p + q)
    rw [show s + (p + 1) = s + 1 + p by omega, ih]

/-- The separated union of a permutation of `1,…,p` and one of `1,…,q` is a
permutation of `1,…,p+q+1`, including when either component is empty. -/
theorem separatedUnion_valid {a b : List ℕ} {p q : ℕ}
    (ha : a.Perm (List.range' 1 p)) (hb : b.Perm (List.range' 1 q)) :
    (separatedUnion a b).Perm (List.range' 1 (p + q + 1)) := by
  have h := separatedUnion_perm ha hb
  suffices e : separatedUnion (List.range' 1 p) (List.range' 1 q) =
      List.range' 1 (p + q + 1) by simpa only [e] using h
  unfold separatedUnion
  rw [List.length_range', shiftedInterval, show p + q + 1 = p + (q + 1) by omega,
    ← appendIntervals 1 p (q + 1)]
  change List.range' 1 p ++ ((p + 1) :: List.range' ((p + 1) + 1) q) =
    List.range' 1 p ++ ((1 + p) :: List.range' ((1 + p) + 1) q)
  rw [Nat.add_comm 1 p]

/-- Six interiors in order, with five fresh separators. -/
def six (a b c d e f : List ℕ) : List ℕ :=
  separatedUnion (separatedUnion (separatedUnion (separatedUnion (separatedUnion a b) c) d) e) f

/-- The three six-component rows of the MEDIAN-to-CLOSEST construction. Each column
is a permutation of the three inputs, and every row uses each input twice. -/
def closestTriple (a b c : List ℕ) : List (List ℕ) :=
  [six a b c a b c, six b a a c c b, six c c b b a a]

/-- The decision reduction uses twice the sum budget as its radius. Ill-formed inputs
map to a valid fixed triple with radius zero and two distinct rows. Thus even on
malformed words the output has exactly three rows. -/
def tripleMap (w : List Bool) : List Bool :=
  let noTriple := bitEncode (([[1, 2], [2, 1], [1, 2]], 0) : Instance)
  match bitDecode (α := Instance) w with
  | some ([a, b, c], t) =>
    if wellFormed [a, b, c] then bitEncode ((closestTriple a b c, 2 * t) : Instance) else noTriple
  | _ => noTriple

end Cslib.Complexity.PermutationConsensus
