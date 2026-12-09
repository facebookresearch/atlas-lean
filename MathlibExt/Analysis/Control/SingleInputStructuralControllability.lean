/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Bounds.Defs
public import MathlibExt.Analysis.Control.DiscreteReachabilityMatrix

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Order.Bounds.Basic

/-!
# Single-input structural controllability with nodal time constants

The effective state matrix of the nodal model is `A - Matrix.diagonal p`.
Structural controllability chooses the available parameters while preserving
all a-priori-zero entries. One scalar input may drive every node.

This module proves that one input suffices: for any finite nonempty network in which
each node has an available intrinsic-dynamics parameter or a self-link, the single
all-ones input column admits a controllable realization, and one is the least number
of inputs for which some input matrix does. The realization makes the effective state
matrix diagonal with pairwise distinct entries, so that the Kalman matrix is a
Vandermonde matrix of full row rank.

## References

* N. J. Cowan, E. J. Chastain, D. A. Vilhena, J. S. Freudenberg, C. T. Bergstrom,
  "Nodal dynamics, not degree distributions, determine the structural controllability of
  complex networks", PLoS ONE 7(6) (2012), e38398, Equations (1)–(4) and Proposition 1,
  https://doi.org/10.1371/journal.pone.0038398.
-/

@[expose] public section

namespace WantedExt.Biology.SingleInputStructuralControllabilityWanted

open MathlibExt.Analysis.Control

open scoped Matrix

/-- The nodal network admits a controllable parameter realization with the fixed input
matrix `B`. Zeros of `A` and `p` are structural zeros, so they must remain zero in `A'`
and `p'`; other entries are independent free real parameters, allowed to vanish.
The existing `reachabilityMatrix` at horizon `N` is precisely the Kalman matrix
`[B, (A' - diag(p')) B, …, (A' - diag(p'))^(N-1) B]`. -/
def HasControllableRealization {N P : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (p : Fin N → ℝ) (B : Matrix (Fin N) (Fin P) ℝ) : Prop :=
  ∃ (A' : Matrix (Fin N) (Fin N) ℝ) (p' : Fin N → ℝ),
    (∀ i k, A i k = 0 → A' i k = 0) ∧
    (∀ i, p i = 0 → p' i = 0) ∧
    (reachabilityMatrix (A' - Matrix.diagonal p') B N).rank = N

/-- Diagonal parameter vector with pairwise distinct entries: node `i` gets `(i : ℝ)`. -/
private def diagParam (N : ℕ) : Fin N → ℝ := fun i => (i.val : ℝ)

/-- The entries of `diagParam` are pairwise distinct. -/
private theorem injective_diagParam (N : ℕ) : Function.Injective (diagParam N) := by
  intro a b h
  simp only [diagParam] at h
  exact Fin.val_injective (Nat.cast_injective h)

open scoped Classical in
/-- Realization of the adjacency matrix: diagonal, using the self-link parameter exactly
where the intrinsic pole is a structural zero. -/
private noncomputable def realA {N : ℕ} (_A : Matrix (Fin N) (Fin N) ℝ) (p : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal fun i => if p i = 0 then diagParam N i else 0

open scoped Classical in
/-- Realization of the intrinsic poles: the negated diagonal parameter wherever available. -/
private noncomputable def realP {N : ℕ} (p : Fin N → ℝ) : Fin N → ℝ :=
  fun i => if p i = 0 then 0 else -(diagParam N i)

open scoped Classical in
/-- `realA` preserves every structural zero of `A`: off the diagonal it vanishes, and on
the diagonal it is nonzero only through an available self-link. -/
private theorem realA_zero {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (p : Fin N → ℝ)
    (hnodal : ∀ i, p i ≠ 0 ∨ A i i ≠ 0) (i k : Fin N) (h : A i k = 0) :
    realA A p i k = 0 := by
  by_cases hik : i = k
  · subst hik
    simp only [realA, Matrix.diagonal_apply_eq]
    by_cases hp : p i = 0
    · rw [ite_eq_left hp]
      rcases hnodal i with hpi | hii
      · exact absurd hp hpi
      · exact absurd h hii
    · rw [ite_eq_right hp]
  · simp only [realA, Matrix.diagonal_apply_ne _ hik]

open scoped Classical in
/-- `realP` preserves every structural zero of `p`. -/
private theorem realP_zero {N : ℕ} (p : Fin N → ℝ) (i : Fin N) (h : p i = 0) :
    realP p i = 0 := by
  simp only [realP]
  by_cases hp : p i = 0
  · rw [ite_eq_left hp]
  · exact absurd h hp

open scoped Classical in
/-- The effective state matrix of the realization is the diagonal parameter matrix. -/
private theorem realize_eq {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (p : Fin N → ℝ) :
    realA A p - Matrix.diagonal (realP p) = Matrix.diagonal (diagParam N) := by
  ext i k
  simp only [Matrix.sub_apply]
  by_cases hik : i = k
  · subst hik
    simp only [realA, realP, Matrix.diagonal_apply_eq]
    by_cases hp : p i = 0
    · simp only [ite_eq_left hp, sub_zero]
    · simp only [ite_eq_right hp, zero_sub, neg_neg]
  · simp only [realA, Matrix.diagonal_apply_ne _ hik, sub_zero]

/-- Entries of the Kalman matrix for the diagonal realization with an all-ones input:
row `i`, block `j` is the `j`th power of the `i`th diagonal parameter. -/
private theorem kalman_apply (N : ℕ) (i j : Fin N) (a : Fin 1)
    (B : Matrix (Fin N) (Fin 1) ℝ) (hB : ∀ i a, B i a = 1) :
    reachabilityMatrix (Matrix.diagonal (diagParam N)) B N i (j, a) =
      (diagParam N i) ^ (j : ℕ) := by
  simp only [reachabilityMatrix, Matrix.of_apply, Matrix.diagonal_pow, Matrix.diagonal_mul,
    Pi.pow_apply, hB, mul_one]

/-- The Kalman matrix of the diagonal realization with an all-ones input has full rank:
its `mulVec` is surjective, since the Vandermonde matrix on the diagonal parameters is
invertible. -/
private theorem rank_allOnes (N : ℕ) (B : Matrix (Fin N) (Fin 1) ℝ)
    (hB : ∀ i a, B i a = 1) :
    (reachabilityMatrix (Matrix.diagonal (diagParam N)) B N).rank = N := by
  have hdet : (Matrix.vandermonde (diagParam N)).det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr (injective_diagParam N)
  have hunit : IsUnit (Matrix.vandermonde (diagParam N)).det := isUnit_iff_ne_zero.mpr hdet
  have hsurj : (reachabilityMatrix (Matrix.diagonal (diagParam N)) B N).mulVec.Surjective := by
    intro z
    refine ⟨fun c => ((Matrix.vandermonde (diagParam N))⁻¹ *ᵥ z) c.1, ?_⟩
    have hMV : (reachabilityMatrix (Matrix.diagonal (diagParam N)) B N) *ᵥ
          (fun c => ((Matrix.vandermonde (diagParam N))⁻¹ *ᵥ z) c.1) =
        (Matrix.vandermonde (diagParam N)) *ᵥ
          ((Matrix.vandermonde (diagParam N))⁻¹ *ᵥ z) := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
        Matrix.vandermonde_apply, Fin.sum_univ_one]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [kalman_apply N i j 0 B hB]
    rw [hMV, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  have hcard := Matrix.mulVec_surjective_iff_rank_eq_card.mp hsurj
  rwa [Fintype.card_fin] at hcard

/-- **One input suffices** (Cowan et al., Proposition 1). For any finite nonempty directed
network, if each node has an available nonzero intrinsic-dynamics parameter or a self-link,
then a controllable realization exists with the single all-ones input column. The least
number of independent inputs for which some input matrix admits a controllable realization
is therefore one.

`A` and `p` specify which parameters are available, rather than fixing their values in the
realization. In particular, cancellation between a self-link and an intrinsic pole does not
remove the available diagonal parameter. No positivity assumption on `p` is required.
The hypothesis `0 < N` makes explicit the nonempty-network condition.

Source: N. J. Cowan, E. J. Chastain, D. A. Vilhena, J. S. Freudenberg, C. T. Bergstrom,
"Nodal dynamics, not degree distributions, determine the structural controllability of complex
networks", PLoS ONE 7(6) (2012), e38398, Equations (1)–(4) and Proposition 1,
https://doi.org/10.1371/journal.pone.0038398. -/
public theorem singleInput_structuralControllability {N : ℕ} (hN : 0 < N)
    (A : Matrix (Fin N) (Fin N) ℝ) (p : Fin N → ℝ)
    (hnodal : ∀ i, p i ≠ 0 ∨ A i i ≠ 0) :
    HasControllableRealization A p (fun _ (_ : Fin 1) => 1) ∧
      IsLeast {P : ℕ | ∃ B : Matrix (Fin N) (Fin P) ℝ,
        HasControllableRealization A p B} 1 := by
  have hreal : HasControllableRealization A p (fun _ (_ : Fin 1) => 1) :=
    ⟨realA A p, realP p, realA_zero A p hnodal, realP_zero p, by
      rw [realize_eq A p]
      exact rank_allOnes N _ (fun i a => rfl)⟩
  refine ⟨hreal, ⟨_, hreal⟩, ?_⟩
  rw [mem_lowerBounds]
  intro P hP
  obtain ⟨B, A', p', -, -, hrank⟩ := hP
  rcases Nat.eq_zero_or_pos P with rfl | hpos
  · exfalso
    have hle := Matrix.rank_le_card_width (reachabilityMatrix (A' - Matrix.diagonal p') B N)
    rw [hrank] at hle
    simp only [Fintype.card_prod, Fintype.card_fin, mul_zero] at hle
    omega
  · omega

end WantedExt.Biology.SingleInputStructuralControllabilityWanted
