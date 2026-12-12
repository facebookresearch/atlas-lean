/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.GroupTheory.Perm.Cycle.Factors
public import Mathlib.Logic.Equiv.Fin.Basic

/-! # A one-coordinate forcing and its complementary minor -/

@[expose] public section

namespace Matrix

/-- For a square matrix `A` of size `n + 1` over a commutative ring, if `A *ᵥ v` is
`s` in row `i` and zero elsewhere, then `det A * v o` is `s` times the signed minor
obtained by deleting row `i` and column `o`. No invertibility or distinctness is needed.

Sources: R. P. Araujo and L. A. Liotta, *The topological requirements for robust perfect
adaptation in networks of any size*, doi:10.1038/s41467-018-04151-6, Supplementary Note 2.1;
the division-free commutative-ring version is derived here. -/
theorem det_mul_apply_of_mulVec_eq_single {R : Type*} [CommRing R] {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) R} {v : Fin (n + 1) → R}
    {i : Fin (n + 1)} (o : Fin (n + 1)) {s : R} (h : A *ᵥ v = Pi.single i s) :
    A.det * v o = ((-1) ^ (i.val + o.val) * (A.submatrix i.succAbove o.succAbove).det) * s := by
  calc
    _ = (A.adjugate *ᵥ (A *ᵥ v)) o := by
      simp only [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul]
    _ = _ := by
      rw [h]
      change A.adjugate o ⬝ᵥ Pi.single i s = _
      rw [dotProduct_single, adjugate_fin_succ_eq_det_submatrix]

/-- Given omitted row `i`, omitted column `o` of a square matrix of size `n + 1`, and a
permutation `σ` of its `n` remaining column slots onto row slots, the completed permutation
sends `o` to `i` and `o.succAbove k` to `i.succAbove (σ k)` for each remaining slot `k`.

Sources: Araujo and Liotta, doi:10.1038/s41467-018-04151-6, Supplementary Note 2.3
(the permutation completing a minor term, made explicit here). -/
def completeMinorPerm {n : ℕ} (i o : Fin (n + 1)) (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n + 1)) :=
  ((finSuccEquiv' o).trans σ.optionCongr).trans (finSuccEquiv' i).symm

/-- For any matrix `A` of size `n + 1` over a commutative ring and row `i` and column `o`,
the determinant after deleting `i,o` is a signed sum over the `n!` permutations of `Fin n`.
Complete each permutation by the edge `o → i`. The other edges in that cycle give the path
from `i` to `o` (empty if `i = o`); off-path moved vertices contribute one product per
nontrivial cycle, and off-path fixed points contribute diagonal entries. No nonvanishing
assumptions are made on the entries or the products.

Sources: Araujo and Liotta, doi:10.1038/s41467-018-04151-6, Supplementary Note 2.3;
the formula uses the sign of the permutation of the minor. -/
theorem det_submatrix_succAbove_eq_sum_cycleProducts {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (i o : Fin (n + 1)) :
    (A.submatrix i.succAbove o.succAbove).det = ∑ σ : Equiv.Perm (Fin n),
      let τ := completeMinorPerm i o σ
      let src := o.succAbove
      let edge := fun k => A (τ (src k)) (src k)
      let onPath := fun k => τ.SameCycle i (src k)
      let offPath := Finset.univ.filter fun k => ¬onPath k
      let fixed := offPath.filter fun k => τ (src k) = src k
      let moved := offPath.filter fun k => ¬τ (src k) = src k
      let cycle := fun k => τ.cycleOf (src k)
      Equiv.Perm.sign σ • ((∏ k ∈ Finset.univ.filter onPath, edge k) *
        ((∏ c ∈ moved.image cycle, ∏ k ∈ moved.filter (fun k => cycle k = c), edge k) *
          ∏ k ∈ fixed, A (src k) (src k))) := by
  rw [det_apply]
  apply Finset.sum_congr rfl
  intro σ _
  dsimp only
  let τ := completeMinorPerm i o σ
  let edge := fun k => A (τ (o.succAbove k)) (o.succAbove k)
  let onPath := fun k => τ.SameCycle i (o.succAbove k)
  let offPath := Finset.univ.filter fun k => ¬onPath k
  let fix := fun k => τ (o.succAbove k) = o.succAbove k
  let moved := offPath.filter fun k => ¬fix k
  let cycle := fun k => τ.cycleOf (o.succAbove k)
  have he (k) : (A.submatrix i.succAbove o.succAbove) (σ k) k = edge k := by
    simp [edge, τ, completeMinorPerm, Equiv.optionCongr, submatrix_apply]
  simp_rw [he]
  congr 1
  rw [Finset.prod_fiberwise_of_maps_to (g := cycle) (s := moved)
    (fun k hk => Finset.mem_image_of_mem cycle hk) edge]
  have hd : (∏ k ∈ offPath.filter fix, A (o.succAbove k) (o.succAbove k)) =
      ∏ k ∈ offPath.filter fix, edge k := by
    apply Finset.prod_congr rfl
    intro k hk
    exact (congrArg (fun j => A j (o.succAbove k)) (Finset.mem_filter.mp hk).2).symm
  rw [hd, mul_comm (∏ k ∈ moved, edge k), Finset.prod_filter_mul_prod_filter_not offPath fix,
    Finset.prod_filter_mul_prod_filter_not Finset.univ onPath]

end Matrix
