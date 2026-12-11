/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import MathlibExt.LinearAlgebra.Matrix.Compound
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Logic.Equiv.Set
import Mathlib.Tactic.Ring

/-!
# Expected determinant under independent rescaled row sampling

Cauchy–Binet expands each sampled Gram determinant over subsets of draw positions. The inverse
probability factors on those positions cancel, and summing the unused draws gives one. The
ordered squared minors that remain sum to a factorial times the full Gram determinant.
-/

open Matrix Finset
open Set.powersetCard

namespace RescaledSampling

private noncomputable abbrev gram {n d k : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (q : Fin n → ℝ) (π : Fin k → Fin n) : Matrix (Fin d) (Fin d) ℝ :=
  ∑ t, (q (π t))⁻¹ • Matrix.vecMulVec (X (π t)) (X (π t))

private noncomputable abbrev sqMinor {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (u : Fin d → Fin n) : ℝ := (X.submatrix u id).det ^ 2

/- The determinant of the rescaled Gram matrix is a weighted sum of squared sampled minors. -/
private theorem gram_binet {n d k : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (q : Fin n → ℝ)
    (π : Fin k → Fin n) :
    (gram X q π).det = ∑ s : Set.powersetCard (Fin k) d,
      (∏ i : Fin d, (q (π (ofFinEmbEquiv.symm s i)))⁻¹) *
        sqMinor X (π ∘ (ofFinEmbEquiv.symm s)) := by
  classical
  let A := X.submatrix π id
  let B : Matrix (Fin k) (Fin d) ℝ := fun t j ↦ (q (π t))⁻¹ * A t j
  have hgram : gram X q π = A.transpose * B := by
    ext i j
    rw [gram, Matrix.sum_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun t _ ↦ mul_left_comm (q (π t))⁻¹ (A t i) (A t j)
  rw [hgram, Matrix.det_mul_eq_sum_minors]
  apply Finset.sum_congr rfl
  intro s _
  let e : Fin d → Fin k := ofFinEmbEquiv.symm s
  let M := X.submatrix (π ∘ e) id
  change M.transpose.det * (Matrix.of fun i j ↦ (q (π (e i)))⁻¹ * M i j).det =
    (∏ i, (q (π (e i)))⁻¹) * M.det ^ 2
  rw [Matrix.det_transpose, Matrix.det_mul_column (fun i ↦ (q (π (e i)))⁻¹) M, pow_two]
  exact mul_left_comm _ _ _

/- Inverting the weights on the slots selected by `e` leaves the unweighted sum of `F`. -/
private theorem seq_marginal {n d k : ℕ} (q : Fin n → ℝ) (hq : ∀ i, q i ≠ 0)
    (hs : ∑ i, q i = 1) (e : Fin d ↪ Fin k) (F : (Fin d → Fin n) → ℝ) :
    (∑ π : Fin k → Fin n, (∏ t, q (π t)) * ((∏ i, (q (π (e i)))⁻¹) * F (π ∘ e))) =
      ∑ u : Fin d → Fin n, F u := by
  classical
  let : Fintype (Set.range e) := Subtype.fintype (· ∈ Set.range e)
  let C := {t : Fin k // t ∉ Set.range e}
  let r := Equiv.ofInjective e e.injective
  let split : (Fin k → Fin n) ≃ (Fin d → Fin n) × (C → Fin n) :=
    (Equiv.piEquivPiSubtypeProd (· ∈ Set.range e) (fun _ => Fin n)).trans
      ((r.symm.arrowCongr (Equiv.refl (Fin n))).prodCongr (Equiv.refl _))
  have mass : (∑ v : C → Fin n, ∏ t, q (v t)) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : C) (i : Fin n) => q i)]
    simp [hs]
  calc
    _ = ∑ uv : (Fin d → Fin n) × (C → Fin n), (∏ t, q (uv.2 t)) * F uv.1 := by
      refine Fintype.sum_equiv split _ _ fun π => ?_
      change _ = (∏ t : C, q (π t.val)) * F (π ∘ e)
      have slots : (∏ t, q (π t)) = (∏ i, q (π (e i))) * ∏ t : C, q (π t.val) := by
        rw [← Fintype.prod_subtype_mul_prod_subtype (· ∈ Set.range e) (fun t => q (π t))]
        exact congrArg (· * ∏ t : C, q (π t.val)) (r.prod_comp (fun t => q (π t.val))).symm
      have cancel : (∏ i, q (π (e i))) * (∏ i, (q (π (e i)))⁻¹) = 1 := by
        rw [← Finset.prod_mul_distrib]
        simp [hq]
      rw [slots, mul_assoc, mul_left_comm (∏ t : C, q (π t.val)), ← mul_assoc, cancel, one_mul]
    _ = _ := by simp [Fintype.sum_prod_type, ← Finset.sum_mul, mass]

/- A repeated row makes the sampled minor vanish. -/
private theorem sqMinor_eq_zero_of_not_injective {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    {u : Fin d → Fin n} (hu : ¬ Function.Injective u) : sqMinor X u = 0 := by
  obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hu
  have hrow : (X.submatrix u id) i = (X.submatrix u id) j := congrArg X hij
  simp [sqMinor, Matrix.det_zero_of_row_eq hne hrow]

/- Reordering the sampled rows preserves the squared minor. -/
private theorem sqMinor_comp_perm {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (u : Fin d → Fin n) (σ : Equiv.Perm (Fin d)) : sqMinor X (u ∘ σ) = sqMinor X u := by
  change ((X.submatrix u id).submatrix σ (Equiv.refl _)).det ^ 2 = _
  rw [← sq_abs, Matrix.abs_det_submatrix_equiv_equiv, sq_abs]

private def enumerateRows {n d : ℕ} (p : Set.powersetCard (Fin n) d × Equiv.Perm (Fin d)) :
    Fin d ↪ Fin n :=
  p.2.toEmbedding.trans (ofFinEmbEquiv.symm p.1).toEmbedding

private theorem enumerateRows_image {n d : ℕ} (s : Set.powersetCard (Fin n) d)
    (σ : Equiv.Perm (Fin d)) : ofFinEmb d (Fin n) (enumerateRows (s, σ)) = s := by
  apply SetLike.ext
  intro x
  rw [mem_ofFinEmb_iff_mem_range]
  change x ∈ Set.range (ofFinEmbEquiv.symm s ∘ σ) ↔ x ∈ s
  rw [σ.surjective.range_comp]
  exact mem_range_ofFinEmbEquiv_symm_iff_mem _ _

/- Enumerating a subset in all possible orders gives each embedding exactly once. -/
private theorem enumerateRows_bijective {n d : ℕ} : Function.Bijective (@enumerateRows n d) := by
  constructor
  · rintro ⟨s, σ⟩ ⟨t, τ⟩ h
    have hst := congrArg (ofFinEmb d (Fin n)) h
    simp only [enumerateRows_image] at hst
    subst t
    have : σ = τ := by
      apply Equiv.ext
      intro i
      exact (ofFinEmbEquiv.symm s).injective (DFunLike.congr_fun h i)
    simp [this]
  · intro u
    let s := ofFinEmb d (Fin n) u
    let g (i : Fin d) : s.val :=
      ⟨u i, (mem_ofFinEmb_iff_mem_range d (Fin n) u _).2 ⟨i, rfl⟩⟩
    have hg : Function.Bijective g := by
      constructor
      · intro i j h
        exact u.injective (congrArg Subtype.val h)
      · rintro ⟨y, hy⟩
        obtain ⟨i, rfl⟩ := (mem_ofFinEmb_iff_mem_range d (Fin n) u y).1 hy
        exact ⟨i, rfl⟩
    let σ := (Equiv.ofBijective g hg).trans (orderIsoOfFin s).toEquiv.symm
    refine ⟨(s, σ), DFunLike.ext _ _ fun i ↦ ?_⟩
    exact congrArg Subtype.val ((orderIsoOfFin s).toEquiv.apply_symm_apply (g i))

/- Each sorted squared minor occurs once for each permutation of its rows. -/
private theorem sum_sqMinor_embeddings {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) :
    (∑ u : Fin d ↪ Fin n, sqMinor X u) = (d.factorial : ℝ) *
      ∑ s : Set.powersetCard (Fin n) d, sqMinor X (ofFinEmbEquiv.symm s) := by
  classical
  rw [← (Equiv.ofBijective _ enumerateRows_bijective).sum_comp (fun u ↦ sqMinor X u)]
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  change (∑ σ : Equiv.Perm (Fin d), sqMinor X (ofFinEmbEquiv.symm s ∘ σ)) = _
  simp [sqMinor_comp_perm, Fintype.card_perm, nsmul_eq_mul]

/- Summing squared minors over all ordered row samples gives `d!` times the Gram determinant. -/
private theorem ordered_minors {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) :
    (∑ u : Fin d → Fin n, sqMinor X u) = (d.factorial : ℝ) * (Xᵀ * X).det := by
  classical
  calc
    _ = ∑ u : Fin d ↪ Fin n, sqMinor X u := by
      symm
      refine Fintype.sum_of_injective (fun u : Fin d ↪ Fin n ↦ (u : Fin d → Fin n))
        DFunLike.coe_injective _ _ ?_ (fun _ ↦ rfl)
      intro u hu
      exact sqMinor_eq_zero_of_not_injective X (fun h ↦ hu ⟨⟨u, h⟩, rfl⟩)
    _ = _ := by
      rw [sum_sqMinor_embeddings, Matrix.det_mul_eq_sum_minors]
      congr 1
      apply Finset.sum_congr rfl
      intro s _
      change _ = ((X.submatrix (ofFinEmbEquiv.symm s) id).transpose).det * _
      rw [Matrix.det_transpose, sqMinor, pow_two]

end RescaledSampling

open RescaledSampling in
/-- **Rescaled volume-sampling determinant identity.** Sample $k\ge d$ rows independently with
replacement from a real $n\times d$ matrix $X$, with positive probabilities $q_i$ summing to one.
The expectation is written as an explicit finite sum over ordered sequences, weighted by the
product of the draw probabilities; no measure theory or full-rank hypothesis is needed.
The expected determinant of the sum of the sampled outer products, each divided by its draw
probability, equals $k!/(k-d)!$ times $\det(X^{\mathsf T}X)$.

Source: M. Dereziński, M. K. Warmuth and D. Hsu, *Leveraged volume sampling for linear
regression*, Advances in Neural Information Processing Systems 31 (NeurIPS 2018), 2505–2514,
read in [arXiv:1802.06749v3, Proposition 2, p. 5](https://arxiv.org/pdf/1802.06749v3#page=5)
and Appendix B.1, pp. 12–13 ([preprint DOI](https://doi.org/10.48550/arXiv.1802.06749)). -/
public theorem Matrix.sum_rescaled_gram_det {n d k : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (q : Fin n → ℝ) (hq : ∀ i, 0 < q i) (hs : ∑ i, q i = 1) (hk : d ≤ k) :
    (∑ π : Fin k → Fin n, (∏ t, q (π t)) *
      (∑ t, (q (π t))⁻¹ • Matrix.vecMulVec (X (π t)) (X (π t))).det) =
      ((k.factorial : ℝ) / (k - d).factorial) * (Xᵀ * X).det := by
  classical
  change (∑ π : Fin k → Fin n, (∏ t, q (π t)) * (gram X q π).det) = _
  simp_rw [gram_binet, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hs' (s : Set.powersetCard (Fin k) d) := seq_marginal q (fun i ↦ (hq i).ne') hs
    (ofFinEmbEquiv.symm s).toEmbedding (sqMinor X)
  simp_rw [show ∀ s : Set.powersetCard (Fin k) d,
    (∑ π : Fin k → Fin n, (∏ t, q (π t)) *
      ((∏ i, (q (π (ofFinEmbEquiv.symm s i)))⁻¹) * sqMinor X (π ∘ ofFinEmbEquiv.symm s))) =
      (d.factorial : ℝ) * (Xᵀ * X).det from fun s ↦ (hs' s).trans (ordered_minors X)]
  have hratio : (k.descFactorial d : ℝ) = (k.factorial : ℝ) / (k - d).factorial := by
    apply (eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))).mpr
    rw [mul_comm, ← Nat.cast_mul, Nat.factorial_mul_descFactorial hk]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hratio,
    ← Nat.card_eq_fintype_card, Set.powersetCard.card, Nat.card_eq_fintype_card, Fintype.card_fin,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  ring
