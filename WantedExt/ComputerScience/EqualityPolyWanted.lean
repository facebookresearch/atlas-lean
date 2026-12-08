/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# The multilinear equality polynomial on the Boolean hypercube

The equality polynomial, its multilinearity and Boolean correctness, its use in
multilinear extensions, and its linear-time table.
-/
module

public import Batteries.Util.ProofWanted
public import WantedExt.Complexity.KeyTheorems.AlgebrizationWanted
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Degrees

@[expose] public section

namespace MetaMathlibExt.ComputerScience.EqualityPoly

open MetaMathlibExt.Complexity.KeyTheorems.Algebrization

/-- **Equality polynomial.** Let `s` be a natural number and `F` a field. The equality
polynomial is `∏ i, (X (inl i) * X (inr i) + (1 - X (inl i)) * (1 - X (inr i)))`,
the polynomial `eq̃(x,y) = ∏_{i=1}^{s} (x_i y_i + (1 - x_i)(1 - y_i)) ∈ F[x_1,…,x_s,y_1,…,y_s]`. -/
noncomputable def eqPoly {s : ℕ} {F : Type*} [Field F] : MvPolynomial (Fin s ⊕ Fin s) F :=
  ∏ i : Fin s, (MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr i)
    + (1 - MvPolynomial.X (Sum.inl i)) * (1 - MvPolynomial.X (Sum.inr i)))

/-- **Equality polynomial (evaluation).** Let `s` be a natural number, `F` a field and
`x, y ∈ F ^ s`. The equality polynomial evaluated at `(x, y)` is
`∏ i, (x i * y i + (1 - x i) * (1 - y i))`, the evaluation of
`eq̃(x,y) = ∏_{i=1}^{s} (x_i y_i + (1 - x_i)(1 - y_i)) ∈ F[x_1,…,x_s,y_1,…,y_s]`. -/
noncomputable def equalityPoly {s : ℕ} {F : Type*} [Field F]
    (x y : Fin s → F) : F :=
  ∏ i : Fin s, (x i * y i + (1 - x i) * (1 - y i))

/-- **Boolean vectors in the field.** Embed `{0,1}^s`, represented as `Fin s → Bool`,
into `F ^ s` by sending `true` to `1` and `false` to `0`. -/
def boolVec {s : ℕ} {F : Type*} [Field F] (a : Fin s → Bool) : Fin s → F :=
  fun i => if a i then 1 else 0

/-- **Multilinear extension of an `F`-valued Boolean function.** Let `F` be a field,
`s` a natural number and `f : {0,1}^s → F`. The multilinear extension of `f` at
`r ∈ F ^ s` is `∑ b, f b * ∏ i, (if b i then r i else 1 - r i)`. This generalizes
`MetaMathlibExt.Complexity.KeyTheorems.Algebrization.multilinearExt`, which is the
`Bool`-valued case. -/
noncomputable def multilinearExtF {s : ℕ} {F : Type*} [Field F]
    (f : (Fin s → Bool) → F) (r : Fin s → F) : F :=
  ∑ b : Fin s → Bool, f b * ∏ i : Fin s, (if b i then r i else 1 - r i)

/-- **One layer of the equality table.** Given the table for the first `k` coordinates
and the next coordinate `ri`, produce the table for `k + 1` coordinates by splitting
each entry `v` into `v * (1 - ri)` and `v * ri`. -/
def eqTableStep {F : Type*} [Field F] (t : List F) (ri : F) : List F :=
  t.flatMap (fun v => [v * (1 - ri), v * ri])

/-- **Equality table.** The list of `equalityPoly r (boolVec b)` over all
`b ∈ {0,1}^s`, computed iteratively from the coordinates of `r`. -/
def eqTable {F : Type*} [Field F] (r : List F) : List F :=
  r.foldl eqTableStep [1]

/-- **One counted layer of the equality table.** Apply one layer to the table `t`,
threading an operation counter: for each entry `v`, compute `s = 1 - ri` (one
subtraction), `a = v * s` and `b = v * ri` (two multiplications), adding `1` to the
counter per operation, so `3` per entry. The list is built in the same order as
`eqTableStep` (via reverse). -/
def eqTableStepCounted {F : Type*} [Field F] (acc : List F × ℕ) (ri : F) : List F × ℕ :=
  match acc with
  | (t, c) =>
    match t.foldl (fun (p : List F × ℕ) v =>
      match p with
      | (l, cnt) =>
        let s := 1 - ri
        let cnt1 := cnt + 1
        let a := v * s
        let cnt2 := cnt1 + 1
        let b := v * ri
        let cnt3 := cnt2 + 1
        (b :: a :: l, cnt3)) ([], c) with
    | (lrev, c') => (lrev.reverse, c')

/-- **Counted equality table.** Fold `eqTableStepCounted` over the coordinates of `r`
starting from `([1], 0)`: the list is the equality table and the counter is the
number of field operations performed (one per subtraction/multiplication in the run). -/
def eqTableCounted {F : Type*} [Field F] (r : List F) : List F × ℕ :=
  r.foldl eqTableStepCounted ([1], 0)

/-- **The multilinear equality polynomial on the Boolean hypercube.** Let `s ≥ 1` and
`F` be a field. The equality polynomial
`∏ i, (X (inl i) * X (inr i) + (1 - X (inl i)) * (1 - X (inr i))) ∈ F[x_1,…,x_s,y_1,…,y_s]`
has degree at most `1` in every variable; its evaluation at `(x, y)` is
`∏ i, (x i * y i + (1 - x i) * (1 - y i))`; on `{0,1}^s` it is `1` on the diagonal
and `0` elsewhere; every multilinear extension is the linear combination of its
Boolean values with equality-polynomial coefficients; and the counted iterative table
computes the `2 ^ s` values `eq̃(r, b)` with at most `3 * 2 ^ s` field operations,
counted one per subtraction/multiplication in the run.

Sources:
- Srinath Setty, "Spartan: Efficient and General-Purpose zkSNARKs without Trusted
  Setup", CRYPTO (2020), IACR ePrint 2019/550.
- Binyi Chen, Benedikt Bünz, Dan Boneh, Zhenfei Zhang,
  "HyperPlonk: Plonk with Linear-Time Prover and High-Degree Custom Gates",
  EUROCRYPT (2023), IACR ePrint 2022/1355. -/
public theorem_wanted multilinear_equality_polynomial
    {s : ℕ} (hs : 1 ≤ s) {F : Type*} [Field F] :
    (∀ v : Fin s ⊕ Fin s, MvPolynomial.degreeOf v (eqPoly (s := s) (F := F)) ≤ 1)
    ∧ (∀ x y : Fin s → F,
      MvPolynomial.eval (Sum.elim x y) (eqPoly (s := s) (F := F)) = equalityPoly x y)
    ∧ (∀ a b : Fin s → Bool,
      equalityPoly (boolVec a) (boolVec b) = (if a = b then (1 : F) else 0))
    ∧ (∀ f : (Fin s → Bool) → Bool, ∀ r : Fin s → F,
      multilinearExt f r
        = ∑ b : Fin s → Bool, equalityPoly r (boolVec b) * (if f b then (1 : F) else 0))
    ∧ (∀ f : (Fin s → Bool) → F, ∀ r : Fin s → F,
      multilinearExtF f r
        = ∑ b : Fin s → Bool, equalityPoly r (boolVec b) * f b)
    ∧ (∀ r : Fin s → F,
      ((↑((eqTableCounted (List.ofFn r)).1) : Multiset F)
        = Finset.univ.val.map (fun b : Fin s → Bool => equalityPoly r (boolVec b)))
      ∧ ((eqTableCounted (List.ofFn r)).1.length = 2 ^ s)
      ∧ ((eqTableCounted (List.ofFn r)).1 = eqTable (List.ofFn r))
      ∧ ((eqTableCounted (List.ofFn r)).2 ≤ 3 * 2 ^ s))

end MetaMathlibExt.ComputerScience.EqualityPoly
