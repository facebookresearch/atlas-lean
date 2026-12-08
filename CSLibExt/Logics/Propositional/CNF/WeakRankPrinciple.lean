/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Propositional.CNF.Semantics
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Nat.Pairing
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The weak rank principle

A matrix of rank greater than `n` cannot factor through `n` columns. The algebraic encoding
presents each factorization equation as a polynomial. Over the two-element field, the
perfect-matching and bamboo-tree encodings express the same equations as CNF. In a matching
cell, vertices are active monomials, with an extra active vertex when the target bit is `true`.
In a bamboo cell, the `product` and `prefixSum` variables encode the individual monomials
and their successive parity sums.

See Garlík, Gryaznov, Ren, and Tzameret, [*The Weak Rank Principle: Lower Bounds and
Applications*](https://arxiv.org/abs/2608.08760v1), §4.8 and Definitions 5.8 and 5.19.
-/

@[expose] public section

namespace Cslib.Logic.LegacyPL.WeakRank

open scoped BigOperators

/-- No factorization through width `n` exists if `A` has rank greater than `n`. -/
theorem not_factorizable_of_lt_rank {K : Type*} [Field K] {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) K) (h : n < A.rank) :
    ¬ ∃ (X : Matrix (Fin m) (Fin n) K) (Y : Matrix (Fin n) (Fin m) K), X * Y = A := by
  rintro ⟨X, Y, rfl⟩
  exact (not_lt_of_ge ((Matrix.rank_mul_le_left X Y).trans (Matrix.rank_le_width X))) h

/-- Distinct families of input and extension variables for the two encodings.
Use `matchingEdge` to order the endpoints of an unordered edge. -/
inductive Var where
  | left (i k : ℕ)
  | right (k j : ℕ)
  | product (i j k : ℕ)
  | prefixSum (i j k : ℕ)
  | edge (i j lo hi : ℕ)

/-- The two families of input variables of the algebraic encoding, with no CNF auxiliaries. -/
abbrev InputVar (m n : ℕ) := (Fin m × Fin n) ⊕ (Fin n × Fin m)

/-- The corresponding input variable in the Boolean encodings. -/
def InputVar.toVar {m n : ℕ} : InputVar m n → Var
  | .inl (i, k) => .left i.val k.val
  | .inr (k, j) => .right k.val j.val

/-- The polynomial for cell `(i, j)` in the rank system `Rank⁽ᵐ⁾ₙ(A)`.
The rank system requires every polynomial in this family to vanish. -/
noncomputable def rankSystem {K : Type*} [CommRing K] {m : ℕ} (n : ℕ)
    (A : Matrix (Fin m) (Fin m) K) (i j : Fin m) : MvPolynomial (InputVar m n) K :=
  MvPolynomial.C (A i j) - ∑ k : Fin n,
    MvPolynomial.X (.inl (i, k)) * MvPolynomial.X (.inr (k, j))

/-- Evaluating a rank polynomial gives the residual of the corresponding matrix entry. -/
theorem eval_rankSystem {K : Type*} [CommRing K] {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) K) (v : InputVar m n → K) (i j : Fin m) :
    MvPolynomial.eval v (rankSystem n A i j) =
      A i j - ((Matrix.of fun i k ↦ v (.inl (i, k))) *
        (Matrix.of fun k j ↦ v (.inr (k, j)))) i j := by
  simp [rankSystem, Matrix.mul_apply]

/-- A common zero of the rank system gives, and is given by, a factorization of `A`. -/
theorem common_zero_iff {K : Type*} [CommRing K] {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) K) (v : InputVar m n → K) :
    (∀ i j, MvPolynomial.eval v (rankSystem n A i j) = 0) ↔
      (Matrix.of fun i k ↦ v (.inl (i, k))) *
        (Matrix.of fun k j ↦ v (.inr (k, j))) = A := by
  simp only [eval_rankSystem, sub_eq_zero]
  constructor
  · intro h
    exact Matrix.ext fun i j ↦ (h i j).symm
  · intro h i j
    rw [h]

/-- Over a field, the rank system has no common zero when `n` is below the rank of `A`. -/
theorem no_common_zero_of_lt_rank {K : Type*} [Field K] {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) K) (h : n < A.rank) :
    ¬ ∃ v : InputVar m n → K, ∀ i j, MvPolynomial.eval v (rankSystem n A i j) = 0 := by
  rintro ⟨v, hv⟩
  exact not_factorizable_of_lt_rank A h ⟨_, _, (common_zero_iff A v).mp hv⟩

/-- Encode the variable families into disjoint ranges of natural-number indices. -/
def Var.index : Var → ℕ
  | .left i k => Nat.pair 0 (Nat.pair i k)
  | .right k j => Nat.pair 1 (Nat.pair k j)
  | .product i j k => Nat.pair 2 (Nat.pair i (Nat.pair j k))
  | .prefixSum i j k => Nat.pair 3 (Nat.pair i (Nat.pair j k))
  | .edge i j lo hi => Nat.pair 4 (Nat.pair i (Nat.pair j (Nat.pair lo hi)))

/-- The numerical encoding does not identify distinct variables. -/
theorem Var.index_injective : Function.Injective Var.index := by
  intro a b
  cases a <;> cases b <;> simp [Var.index]

/-- The two orientations of an unordered matching edge name the same variable. -/
def matchingEdge (i j k l : ℕ) : Var := .edge i j (min k l) (max k l)

/-- Interchanging the endpoints of a matching edge does not change its variable. -/
theorem matchingEdge_comm (i j k l : ℕ) : matchingEdge i j k l = matchingEdge i j l k := by
  simp [matchingEdge, min_comm, max_comm]

/-- A single bamboo-tree cell, with zero-based row, column, and inner indices.
The clauses enforce the individual products, successive parity sums, and prescribed output. -/
def bambooCell (n i j : ℕ) (target : Bool) : CNF :=
  match n with
  | 0 => if target then [[]] else []
  | n + 1 =>
      let product := fun k ↦ (Var.product i j k).index
      let sumVar := fun k ↦ (Var.prefixSum i j k).index
      [[(sumVar n, target)]] ++
      (List.range (n + 1)).flatMap (fun k ↦
        let x := (Var.left i k).index
        let y := (Var.right k j).index
        let z := product k
        [[(x, true), (z, false)], [(y, true), (z, false)], [(z, true), (x, false), (y, false)]]) ++
      [[(sumVar 0, true), (product 0, false)], [(product 0, true), (sumVar 0, false)]] ++
      (List.range n).flatMap (fun k ↦
        let x := product (k + 1)
        let y := sumVar k
        let z := sumVar (k + 1)
        [[(x, true), (y, false), (z, true)], [(x, true), (y, true), (z, false)],
         [(x, false), (y, false), (z, false)], [(x, false), (y, true), (z, true)]])

/-- The bamboo-tree rank encoding of `XY = A` with inner width `n`.
At width zero, the only target it accepts is the zero matrix. -/
def bambooTree {m : ℕ} (n : ℕ) (A : Fin m → Fin m → Bool) : CNF :=
  (List.finRange m).flatMap fun (i : Fin m) ↦
    (List.finRange m).flatMap fun (j : Fin m) ↦ bambooCell n i.val j.val (A i j)

/-- A single perfect-matching cell of width `n`, at row `i` and column `j`.
When `target` is true, vertex `n` is the extra active point. -/
def matchingCell (n i j : ℕ) (target : Bool) : CNF :=
  let vertices := List.range (n + target.toNat)
  vertices.flatMap fun k ↦
    let guard : CNFClause :=
      if k < n then [((Var.left i k).index, false), ((Var.right k j).index, false)] else []
    let neighbors := vertices.filter (fun l ↦ l != k)
    let edge := fun l ↦ (matchingEdge i j k l).index
    -- Every active vertex has a mate.
    [guard ++ neighbors.map (fun l ↦ (edge l, true))] ++
    -- A selected mate of an active vertex is active; the extra vertex is always active.
    neighbors.flatMap (fun l ↦
      if l < n then
        [guard ++ [(edge l, false), ((Var.left i l).index, true)],
         guard ++ [(edge l, false), ((Var.right l j).index, true)]]
      else []) ++
    -- An active vertex has at most one mate.
    neighbors.flatMap (fun l ↦ neighbors.filterMap fun r ↦
      if l < r then some (guard ++ [(edge l, false), (edge r, false)]) else none)

/-- The perfect-matching rank encoding of `XY = A` with inner width `n`.
Each output bit selects the even or odd matching clauses for its own matrix cell. -/
def perfectMatching {m : ℕ} (n : ℕ) (A : Fin m → Fin m → Bool) : CNF :=
  (List.finRange m).flatMap fun (i : Fin m) ↦
    (List.finRange m).flatMap fun (j : Fin m) ↦ matchingCell n i.val j.val (A i j)

end Cslib.Logic.LegacyPL.WeakRank
