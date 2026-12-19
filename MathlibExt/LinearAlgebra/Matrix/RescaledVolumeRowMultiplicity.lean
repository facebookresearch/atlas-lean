/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import MathlibExt.LinearAlgebra.Matrix.Compound
import MathlibExt.LinearAlgebra.Matrix.DeterminantLemma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Fintype.Perm
import Mathlib.Logic.Equiv.Set
import Mathlib.Tactic.Ring

/-!
# Row multiplicities under rescaled volume sampling

Mark each occurrence of a fixed row by a variable. Cauchy–Binet factors the resulting generating
function into an ordinary sampling term and a determinant. The matrix determinant lemma identifies
the linear coefficient in the latter factor with the row leverage score. Differentiation at one
then gives the expected count under the determinant-weighted law on sequences.
-/

open Matrix Finset
open Set.powersetCard

namespace SampleCount

private noncomputable abbrev gram {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (a : Fin n → ℝ) :=
  ∑ j, a j • Matrix.vecMulVec (X j) (X j)

private noncomputable abbrev wt {n d k : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (q : Fin n → ℝ)
    (π : Fin k → Fin n) : ℝ :=
  (∏ t, q (π t)) * (∑ t, (q (π t))⁻¹ • Matrix.vecMulVec (X (π t)) (X (π t))).det

private abbrev occ {n k : ℕ} (π : Fin k → Fin n) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun t ↦ π t = i).card

private noncomputable abbrev sqMinor {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (u : Fin d → Fin n) : ℝ :=
  (X.submatrix u id).det ^ 2

/- Cauchy–Binet for a weighted Gram matrix: each squared minor is weighted by
    the product of the weights on its rows. -/
private theorem gram_binet {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (a : Fin n → ℝ) :
    (gram X a).det = ∑ s : Set.powersetCard (Fin n) d,
      (∏ t : Fin d, a (ofFinEmbEquiv.symm s t)) * sqMinor X (ofFinEmbEquiv.symm s) := by
  classical
  let B : Matrix (Fin n) (Fin d) ℝ := fun i j ↦ a i * X i j
  have hgram : gram X a = X.transpose * B := by
    ext i j
    rw [gram, Matrix.sum_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun t _ ↦ mul_left_comm (a t) (X t i) (X t j)
  rw [hgram, Matrix.det_mul_eq_sum_minors]
  apply Finset.sum_congr rfl
  intro s _
  let e : Fin d → Fin n := ofFinEmbEquiv.symm s
  let M := X.submatrix e id
  change M.transpose.det * (Matrix.of fun i j ↦ a (e i) * M i j).det =
    (∏ i, a (e i)) * M.det ^ 2
  rw [Matrix.det_transpose, Matrix.det_mul_column (fun i ↦ a (e i)) M, pow_two]
  exact mul_left_comm _ _ _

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

/- Enumerating each subset in all possible orders gives each embedding exactly once. -/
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

/- Summing over ordered row samples counts each weighted squared minor `d!` times. -/
private theorem ordered_weighted {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (a : Fin n → ℝ) :
    (∑ u : Fin d → Fin n, (∏ t, a (u t)) * sqMinor X u) = (d.factorial : ℝ) * (gram X a).det := by
  classical
  let F (u : Fin d → Fin n) := (∏ t, a (u t)) * sqMinor X u
  have hperm (u : Fin d → Fin n) (σ : Equiv.Perm (Fin d)) : F (u ∘ σ) = F u := by
    unfold F
    congr 1
    · exact Equiv.prod_comp σ (fun i ↦ a (u i))
    · change ((X.submatrix u id).submatrix σ (Equiv.refl _)).det ^ 2 = _
      rw [← sq_abs, Matrix.abs_det_submatrix_equiv_equiv, sq_abs]
  calc
    _ = ∑ u : Fin d ↪ Fin n, F u := by
      symm
      refine Fintype.sum_of_injective (fun u : Fin d ↪ Fin n ↦ (u : Fin d → Fin n))
        DFunLike.coe_injective _ F ?_ (fun _ ↦ rfl)
      intro u hu
      have hn : ¬ Function.Injective u := fun h ↦ hu ⟨⟨u, h⟩, rfl⟩
      obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hn
      have hrow : (X.submatrix u id) i = (X.submatrix u id) j := congrArg X hij
      simp [F, sqMinor, Matrix.det_zero_of_row_eq hne hrow]
    _ = _ := by
      rw [gram_binet, ← (Equiv.ofBijective _ enumerateRows_bijective).sum_comp (fun u ↦ F u),
        Fintype.sum_prod_type, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      change (∑ σ : Equiv.Perm (Fin d), F (ofFinEmbEquiv.symm s ∘ σ)) =
        (d.factorial : ℝ) * F (ofFinEmbEquiv.symm s)
      simp [hperm, Fintype.card_perm, nsmul_eq_mul]

/- Cancelling `q` on the slots selected by `e` leaves their marks in the sum against `F`.
Each of the remaining `k - d` slots contributes a factor of `∑ i, q i * a i`. -/
private theorem marked_slots {n d k : ℕ} (q a : Fin n → ℝ) (hq : ∀ i, q i ≠ 0)
    (e : Fin d ↪ Fin k) (F : (Fin d → Fin n) → ℝ) :
    (∑ π : Fin k → Fin n, (∏ t, q (π t) * a (π t)) * ((∏ j, (q (π (e j)))⁻¹) * F (π ∘ e))) =
      (∑ i, q i * a i) ^ (k - d) * ∑ u : Fin d → Fin n, (∏ j, a (u j)) * F u := by
  classical
  let : Fintype (Set.range e) := Subtype.fintype (· ∈ Set.range e)
  let C := {t : Fin k // t ∉ Set.range e}
  let b (i : Fin n) := q i * a i
  let r := Equiv.ofInjective e e.injective
  let split : (Fin k → Fin n) ≃ (Fin d → Fin n) × (C → Fin n) :=
    (Equiv.piEquivPiSubtypeProd (· ∈ Set.range e) (fun _ => Fin n)).trans
      ((r.symm.arrowCongr (Equiv.refl (Fin n))).prodCongr (Equiv.refl _))
  have hcard : Fintype.card C = k - d := by
    rw [Fintype.card_subtype_compl, ← Fintype.card_congr r]
    simp
  have mass : (∑ v : C → Fin n, ∏ t, b (v t)) = (∑ i, b i) ^ (k - d) := by
    rw [← Fintype.prod_sum (fun (_ : C) (i : Fin n) => b i)]
    simp [hcard]
  calc
    _ = ∑ uv : (Fin d → Fin n) × (C → Fin n),
        (∏ t, b (uv.2 t)) * ((∏ j, a (uv.1 j)) * F uv.1) := by
      refine Fintype.sum_equiv split _ _ fun π => ?_
      change (∏ t, b (π t)) * _ = (∏ t : C, b (π t.val)) * ((∏ j, a (π (e j))) * F (π ∘ e))
      have slots : (∏ t, b (π t)) = (∏ j, b (π (e j))) * ∏ t : C, b (π t.val) := by
        rw [← Fintype.prod_subtype_mul_prod_subtype (· ∈ Set.range e) (fun t => b (π t))]
        exact congrArg (· * ∏ t : C, b (π t.val)) (r.prod_comp (fun t => b (π t.val))).symm
      have cancel : (∏ j, b (π (e j))) * (∏ j, (q (π (e j)))⁻¹) = ∏ j, a (π (e j)) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ => ?_
        dsimp only [b]
        rw [mul_right_comm, mul_inv_cancel₀ (hq _), one_mul]
      rw [slots, mul_comm (∏ j, b (π (e j))), mul_assoc, ← mul_assoc (∏ j, b (π (e j))), cancel]
    _ = _ := by
      simp only [Fintype.sum_prod_type, ← Finset.sum_mul, mass, ← Finset.mul_sum]
      rfl

/- Evaluating at one gives the total weight; differentiating there gives the weighted count. -/
private lemma mean_of_generating {α : Type*} [Fintype α] (w : α → ℝ) (N : α → ℕ) (r : ℕ)
    (p ℓ Z : ℝ) (hZ : 0 < Z)
    (h : ∀ z : ℝ, (∑ u, w u * z ^ N u) = (1 + (z - 1) * p) ^ r * (1 + (z - 1) * ℓ) * Z) :
    0 < ∑ u, w u ∧ (∑ u, w u * (N u : ℝ)) / (∑ u, w u) = (r : ℝ) * p + ℓ := by
  have htotal : ∑ u, w u = Z := by simpa using h 1
  have hleft : HasDerivAt (fun z : ℝ => ∑ u, w u * z ^ N u) (∑ u, w u * (N u : ℝ)) 1 := by
    apply HasDerivAt.fun_sum
    intro u _
    simpa using (hasDerivAt_pow (N u) (1 : ℝ)).const_mul (w u)
  have haff (a : ℝ) : HasDerivAt (fun z : ℝ => 1 + (z - 1) * a) a 1 := by
    simpa using ((((hasDerivAt_id (1 : ℝ)).sub_const 1).mul_const a).const_add 1)
  have hright : HasDerivAt (fun z : ℝ => (1 + (z - 1) * p) ^ r * (1 + (z - 1) * ℓ) * Z)
      (((r : ℝ) * p + ℓ) * Z) 1 := by
    simpa using (((haff p).fun_pow r).fun_mul (haff ℓ)).mul_const Z
  simp_rw [h] at hleft
  rw [htotal]
  exact ⟨hZ, (div_eq_iff hZ.ne').2 (hleft.unique hright)⟩

private lemma marked_det_sum {n d k : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (q a : Fin n → ℝ)
    (hq : ∀ i, q i ≠ 0) :
    (∑ π : Fin k → Fin n, wt X q π * ∏ t, a (π t)) =
      (k.descFactorial d : ℝ) * (∑ i, q i * a i) ^ (k - d) * (gram X a).det := by
  classical
  have hw (π : Fin k → Fin n) : wt X q π * ∏ t, a (π t) = (∏ t, q (π t) * a (π t)) *
      (gram (X.submatrix π id) (fun t ↦ (q (π t))⁻¹)).det := by
    rw [Finset.prod_mul_distrib, wt]
    change _ = _ * (∑ t, (q (π t))⁻¹ • Matrix.vecMulVec (X (π t)) (X (π t))).det
    ring
  conv_lhs => simp only [hw, gram_binet, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hj (s : Set.powersetCard (Fin k) d) :
      (∑ π : Fin k → Fin n, (∏ t, q (π t) * a (π t)) *
        ((∏ j, (q (π (ofFinEmbEquiv.symm s j)))⁻¹) *
          sqMinor (X.submatrix π id) (ofFinEmbEquiv.symm s))) =
        (∑ i, q i * a i) ^ (k - d) * ((d.factorial : ℝ) * (gram X a).det) := by
    exact (marked_slots q a hq (ofFinEmbEquiv.symm s).toEmbedding (sqMinor X)).trans
      (congrArg _ (ordered_weighted X a))
  simp_rw [hj]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
    Set.powersetCard.card, Nat.card_eq_fintype_card, Fintype.card_fin,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  ring

private lemma gram_at_one {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) :
    gram X (fun _ ↦ 1) = Xᵀ * X := by
  ext i j
  simp only [gram, Matrix.sum_apply, one_smul, vecMulVec_apply, Matrix.mul_apply, transpose_apply]

private lemma tilted_gram {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (i : Fin n) (z : ℝ) :
    gram X (fun j ↦ if j = i then z else 1) = Xᵀ * X + (z - 1) • vecMulVec (X i) (X i) := by
  classical
  rw [← gram_at_one]
  unfold gram
  have h (j : Fin n) : (if j = i then z else 1) • vecMulVec (X j) (X j) =
      (1 : ℝ) • vecMulVec (X j) (X j) + (if j = i then (z-1) • vecMulVec (X i) (X i) else 0) := by
    by_cases hji : j = i
    · subst j
      simp [sub_smul]
    · simp [hji]
  simp_rw [h]
  rw [Finset.sum_add_distrib]
  simp

private lemma marked_prod {n k : ℕ} (π : Fin k → Fin n) (i : Fin n) (z : ℝ) :
    (∏ t, if π t = i then z else 1) = z ^ occ π i := by
  classical
  rw [← Finset.prod_filter]
  simp [occ]

private lemma marked_mass {n : ℕ} (q : Fin n → ℝ) (hs : ∑ j, q j = 1) (i : Fin n) (z : ℝ) :
    (∑ j, q j * (if j = i then z else 1)) = 1 + (z - 1) * q i := by
  classical
  have h (j : Fin n) : q j * (if j = i then z else 1) = q j +
      (if j = i then (z - 1) * q i else 0) := by
    by_cases hji : j = i
    · subst j
      simp
      ring
    · simp [hji]
  simp_rw [h]
  simp [Finset.sum_add_distrib, hs]

private lemma gram_pos {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (hr : X.rank = d) :
    0 < (Xᵀ * X).det := by
  have hu : IsUnit (Xᵀ * X) := by
    apply Matrix.mulVec_surjective_iff_isUnit.mp
    apply Matrix.mulVec_surjective_iff_rank_eq_card.mpr
    rw [Matrix.rank_transpose_mul_self, hr, Fintype.card_fin]
  have hp : (Xᵀ * X).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self X
  have hd := isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp hu)
  exact (hp.posDef_iff_det_ne_zero.mpr hd).det_pos

private lemma det_tilt {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (hr : X.rank = d)
    (i : Fin n) (z : ℝ) : (gram X (fun j ↦ if j = i then z else 1)).det =
      (Xᵀ * X).det * (1 + (z - 1) * (X i ⬝ᵥ (Xᵀ * X)⁻¹ *ᵥ X i)) := by
  rw [tilted_gram, ← Matrix.vecMulVec_smul]
  rw [Matrix.det_add_vecMulVec_of_isUnit_det _ _ _ (isUnit_iff_ne_zero.mpr (gram_pos X hr).ne')]
  simp

end SampleCount

open SampleCount in
/-- **Expected count of a row under rescaled volume sampling.** Let $X$ be a real $n\times d$
matrix of full column rank, with row $j$ equal to $x_j^{\mathsf T}$. Let $q_j>0$ sum to one and
take $k\ge d$ draws with replacement. Weight each ordered draw sequence by its independent-draw
probability times the determinant of its inverse-probability-rescaled Gram matrix. The total
weight is positive, and
the expected multiplicity of row $i$ is $(k-d)q_i+x_i^{\mathsf T}(X^{\mathsf T}X)^{-1}x_i$.
The law is expressed by a ratio of finite sums, without measure theory.

Source: M. Dereziński, M. K. Warmuth and D. Hsu, *Leveraged volume sampling for linear
regression*, Advances in Neural Information Processing Systems 31 (NeurIPS 2018), 2505–2514,
read in [arXiv:1802.06749v3, Proposition 5, p. 7](https://arxiv.org/pdf/1802.06749v3#page=7)
and Appendix B.3, p. 14 ([preprint DOI](https://doi.org/10.48550/arXiv.1802.06749)). Multiplying
entry $i$ of their expected diagonal rescaling by $q_i$ gives the count formula. Allowing zero
rows despite the simplifying convention in §2.1, and the marking proof, are derived here. -/
public theorem Matrix.rescaled_volume_expected_row_count {n d k : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (q : Fin n → ℝ) (i : Fin n) (hX : X.rank = d) (hq : ∀ j, 0 < q j) (hs : ∑ j, q j = 1)
    (hk : d ≤ k) :
    let w := fun π : Fin k → Fin n ↦ (∏ t, q (π t)) *
      (∑ t, (q (π t))⁻¹ • Matrix.vecMulVec (X (π t)) (X (π t))).det
    0 < ∑ π, w π ∧
      (∑ π, w π * ((univ.filter fun t ↦ π t = i).card : ℝ)) / (∑ π, w π) =
        ((k - d : ℕ) : ℝ) * q i + X i ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ X i) := by
  let Z : ℝ := (k.descFactorial d : ℝ) * (Xᵀ * X).det
  have hZ : 0 < Z := mul_pos (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hk)) (gram_pos X hX)
  apply mean_of_generating (wt X q (k := k)) (fun π ↦ occ π i) (k - d) (q i) _ Z hZ
  intro z
  simp_rw [← marked_prod]
  rw [marked_det_sum X q (fun j ↦ if j = i then z else 1) (fun j ↦ (hq j).ne'),
    marked_mass q hs, det_tilt X hX]
  dsimp [Z]
  ring
