/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Avoidance of simultaneous singular blocks

Two disjoint singular blocks furnish two independently normalized kernel vectors. On the
support of each vector its remaining entries parametrize the diagonal coefficients forced
by the kernel equations. Each normalization saves one dimension. One freed coordinate can
carry a scalar input; the second remains zero. The incidence set is thus covered by finitely
many differentiable images of null hyperplanes, including matrices of higher corank.
-/

public section

open Matrix Finset MeasureTheory Filter

namespace MetaMathlibExt.Matrix

/-- A kernel chart on support `S`, with pivot `a`, normalizes `v a = 1` and solves each
row equation on that support for its diagonal coefficient `c i`.

Sources: derived here by solving a homogeneous linear system on a fixed support. -/
private def KernelChart {ι : Type*} (G : Matrix ι ι ℝ) (c : ι → ℝ) (S : Finset ι) (a : ι) : Prop :=
  ∃ v : ι → ℝ, v a = 1 ∧ (∀ i ∈ S, v i ≠ 0) ∧
    ∀ i ∈ S, c i = -(∑ j ∈ S, G i j * v j) / v i

private theorem chart_of_singular {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (G : Matrix ι ι ℝ) (c : ι → ℝ) (b : ι → κ) (k : κ)
    (hs : ((G + diagonal c).toSquareBlock b k).det = 0) :
    ∃ S : Finset ι, ∃ a ∈ S, (∀ i ∈ S, b i = k) ∧ KernelChart G c S a := by
  classical
  let B := (G + diagonal c).toSquareBlock b k
  obtain ⟨w, hw, he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hs
  obtain ⟨a, ha⟩ : ∃ i, w i ≠ 0 := by simpa [funext_iff] using hw
  let u := (w a)⁻¹ • w
  have hua : u a = 1 := by simp [u, ha]
  have hu : B *ᵥ u = 0 := by simp [u, B, he, mulVec_smul]
  let v (i : ι) := if h : b i = k then u ⟨i, h⟩ else 0
  let s := univ.filter fun i : {j // b j = k} ↦ u i ≠ 0
  let S := s.image Subtype.val
  have hmem {i : ι} (h : i ∈ S) : b i = k ∧ v i ≠ 0 := by
    obtain ⟨j, hj, rfl⟩ := mem_image.mp h
    exact ⟨j.property, by simpa [v, j.property] using (mem_filter.mp hj).2⟩
  refine ⟨S, a.val, mem_image.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, by simp [hua]⟩, rfl⟩,
    fun i h ↦ (hmem h).1, v, by simpa [v, a.property] using hua, fun i h ↦ (hmem h).2, ?_⟩
  intro i hi
  have hbi := (hmem hi).1
  have hvi := (hmem hi).2
  let i' : {i // b i = k} := ⟨i, hbi⟩
  have hsum : ∑ j ∈ S, G i j * v j = ∑ j : {j // b j = k}, G i j.val * u j := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ Subtype.val_injective h)]
    simp only [s, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : u j = 0 <;> simp [v, j.property, h]
  have hB : B = G.toSquareBlock b k + diagonal (fun z ↦ c z.val) := by
    ext p q
    by_cases h : p = q
    · subst q; simp [B, toSquareBlock_def]
    · have hne : p.val ≠ q.val := fun e ↦ h (Subtype.ext e)
      simp [B, toSquareBlock_def, diagonal_apply, hne, h]
  rw [hB, add_mulVec] at hu
  have hdiag : (diagonal (fun z : {j // b j = k} ↦ c z.val) *ᵥ u) i' = c i * u i' := by
    simp [mulVec, dotProduct, diagonal_apply, i']
  have heq := congrFun hu i'
  rw [Pi.add_apply, hdiag] at heq
  change (∑ j : {j // b j = k}, G i j.val * u j) + c i * u i' = 0 at heq
  apply (eq_div_iff hvi).2
  rw [hsum]
  have : v i = u i' := by simp [v, hbi, i']
  rw [this]
  linarith

private theorem ae_avoid_pair {V ι : Type*} [Fintype V] [Fintype ι]
    (G : ℝ × (V → ℝ) → Matrix ι ι ℝ) (hG : ∀ i j, Differentiable ℝ (fun y ↦ G y i j))
    (d : (ℝ × (V → ℝ)) × (ι → ℝ) → V → ℝ) (hd : Differentiable ℝ d)
    (S T : Finset ι) (a b : ι) (ha : a ∈ S) (hb : b ∈ T) (hST : Disjoint S T) :
    ∀ᵐ p : V ⊕ ι → ℝ, ∀ y, (fun i ↦ p (.inl i)) = d (y, fun i ↦ p (.inr i)) →
      KernelChart (G y) (fun i ↦ p (.inr i)) S a → ¬KernelChart (G y) (fun i ↦ p (.inr i)) T b := by
  classical
  let Y (r : V ⊕ ι → ℝ) := (r (.inr a), fun i : V ↦ r (.inl i))
  let v (j : ι) (r : V ⊕ ι → ℝ) (i : ι) := if i = j then 1 else r (.inr i)
  let coeff (U : Finset ι) (j : ι) (r : V ⊕ ι → ℝ) (i : ι) :=
    -(∑ l ∈ U, G (Y r) i l * v j r l) / v j r i
  let C (r : V ⊕ ι → ℝ) (i : ι) :=
    if i ∈ S then coeff S a r i else if i ∈ T then coeff T b r i else r (.inr i)
  let Φ (r : V ⊕ ι → ℝ) : V ⊕ ι → ℝ := Sum.elim (d (Y r, C r)) (C r)
  let P := {r : V ⊕ ι → ℝ | r (.inr b) = 0 ∧ (∀ i ∈ S, v a r i ≠ 0) ∧ ∀ i ∈ T, v b r i ≠ 0}
  have hY : Differentiable ℝ Y := by dsimp [Y]; fun_prop
  have hv (j i : ι) : Differentiable ℝ (fun r ↦ v j r i) := by
    by_cases h : i = j <;> simp only [v, h, ite_true, ite_false] <;> fun_prop
  have hC {r} (hr : r ∈ P) : DifferentiableAt ℝ C r := by
    apply differentiableAt_pi.mpr
    intro i
    have hdcoeff (U : Finset ι) (j : ι) (hn : v j r i ≠ 0) :
        DifferentiableAt ℝ (fun r ↦ coeff U j r i) r := by
      have hsum : DifferentiableAt ℝ (fun z ↦ ∑ l ∈ U, G (Y z) i l * v j z l) r :=
        DifferentiableAt.fun_sum fun l _ ↦ (((hG i l).comp hY) r).mul (hv j l r)
      simpa only [coeff, div_eq_mul_inv] using hsum.fun_neg.fun_mul ((hv j i r).fun_inv hn)
    by_cases hs : i ∈ S
    · simpa only [C, ite_eq_left hs] using hdcoeff S a (hr.2.1 i hs)
    · by_cases ht : i ∈ T
      · simpa only [C, ite_eq_right hs, ite_eq_left ht] using hdcoeff T b (hr.2.2 i ht)
      · simpa only [C, ite_eq_right hs, ite_eq_right ht] using
          (differentiable_apply (Sum.inr i : V ⊕ ι) r : DifferentiableAt ℝ _ r)
  have hΦ : DifferentiableOn ℝ Φ P := by
    intro r hr
    apply DifferentiableAt.differentiableWithinAt
    apply differentiableAt_pi.mpr
    rintro (i | i)
    · exact (differentiable_apply i _).comp r ((hd _).comp r ((hY r).prodMk (hC hr)))
    · exact (differentiableAt_pi.mp (hC hr)) i
  have hP : volume P = 0 := measure_mono_null (fun _ h ↦ h.1)
    (Measure.pi_eval_preimage_null (fun _ : V ⊕ ι ↦ volume) (i := .inr b) (s := {0})
      (measure_singleton (0 : ℝ)))
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hΦ hP)] with p hp
  rintro ⟨t, x⟩ he ⟨u, hua, hu, hcu⟩ ⟨w, hwb, hw, hcw⟩
  have hab : a ≠ b := fun e ↦ disjoint_left.mp hST ha (e ▸ hb)
  let r : V ⊕ ι → ℝ := Sum.elim x (fun i ↦ if i = a then t else if i = b then 0 else
    if i ∈ S then u i else if i ∈ T then w i else p (.inr i))
  have hYr : Y r = (t, x) := by simp [Y, r]
  have hvr (i) (hi : i ∈ S) : v a r i = u i := by
    have hbi : i ≠ b := fun e ↦ disjoint_left.mp hST hi (e.symm ▸ hb)
    by_cases h : i = a <;> simp [v, r, h, hua, hi, hbi]
  have hwr (i) (hi : i ∈ T) : v b r i = w i := by
    have hS := disjoint_right.mp hST hi
    have hai : i ≠ a := fun e ↦ hS (e.symm ▸ ha)
    by_cases h : i = b <;> simp [v, r, h, hwb, hi, hS, hai]
  apply hp
  refine ⟨r, ⟨by simp [r, Ne.symm hab], fun i hi ↦ (hvr i hi).symm ▸ hu i hi,
    fun i hi ↦ (hwr i hi).symm ▸ hw i hi⟩, ?_⟩
  have hc : C r = fun i ↦ p (.inr i) := by
    funext i
    by_cases hs : i ∈ S
    · have hsum : ∑ j ∈ S, G (t, x) i j * v a r j = ∑ j ∈ S, G (t, x) i j * u j :=
        sum_congr rfl fun j hj ↦ by rw [hvr j hj]
      simpa only [C, ite_eq_left hs, coeff, hYr, hvr i hs, hsum] using (hcu i hs).symm
    · by_cases ht : i ∈ T
      · have hsum : ∑ j ∈ T, G (t, x) i j * v b r j = ∑ j ∈ T, G (t, x) i j * w j :=
          sum_congr rfl fun j hj ↦ by rw [hwr j hj]
        simpa only [C, ite_eq_right hs, ite_eq_left ht, coeff, hYr, hwr i ht, hsum]
          using (hcw i ht).symm
      · have hi : i ≠ a := fun e ↦ hs (e.symm ▸ ha)
        have hj : i ≠ b := fun e ↦ ht (e.symm ▸ hb)
        simp [C, r, hs, ht, hi, hj]
  funext i
  cases i with
  | inl i => simpa only [Φ, Sum.elim_inl, hYr, hc] using congrFun he.symm i
  | inr i => exact congrFun hc i

/-- Let `G(t,x)` be a differentiable square matrix depending on a scalar and finitely many
state coordinates. Add independent diagonal weights `c`; let the state equation prescribe
one offset per state coordinate by `d(t,x,c)`, differentiably. For almost every joint choice
of the offsets and the weights, at every solution of that state equation no two distinct
blocks of `G(t,x) + diag(c)` can be singular. The fixed block labels need not be ordered.

Sources: derived here by normalized kernel charts and the null-image theorem, to give a
parameter-space version of the single-block condition of Wang, Huang, Antoneli and Golubitsky,
*The structure of infinitesimal homeostasis in input–output networks*, §1.5, Definition 1.12. -/
theorem ae_pairwise_nonsingular_blocks {V ι κ : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
    [DecidableEq κ] (G : ℝ × (V → ℝ) → Matrix ι ι ℝ)
    (hG : ∀ i j, Differentiable ℝ (fun y ↦ G y i j))
    (d : (ℝ × (V → ℝ)) × (ι → ℝ) → V → ℝ) (hd : Differentiable ℝ d) (b : ι → κ) :
    ∀ᵐ p : V ⊕ ι → ℝ, ∀ y, (fun i ↦ p (.inl i)) = d (y, fun i ↦ p (.inr i)) → ∀ k l,
      (((G y + diagonal (fun i ↦ p (.inr i))).toSquareBlock b k).det = 0) →
      (((G y + diagonal (fun i ↦ p (.inr i))).toSquareBlock b l).det = 0) → k = l := by
  classical
  have allCharts := ae_all_iff.mpr fun S ↦ ae_all_iff.mpr fun T ↦ ae_all_iff.mpr fun a ↦
    ae_all_iff.mpr fun b ↦ ae_all_iff.mpr fun ha ↦ ae_all_iff.mpr fun hb ↦
      ae_all_iff.mpr fun hST ↦ ae_avoid_pair G hG d hd S T a b ha hb hST
  filter_upwards [allCharts] with p h
  intro y he k l hk hl
  by_contra hkl
  obtain ⟨S, a, ha, hSk, hS⟩ := chart_of_singular _ _ _ _ hk
  obtain ⟨T, a', ha', hTl, hT⟩ := chart_of_singular _ _ _ _ hl
  have hST := disjoint_left.mpr (fun i hi hj ↦ hkl ((hSk i hi).symm.trans (hTl i hj)))
  exact h S T a a' ha ha' hST y he hS hT

/-- At a simple zero of a finite product of differentiable scalar block determinants along
one input parameter, exactly one block determinant vanishes. The simplicity assumption
excludes simultaneous or tangential crossings rather than deducing transversality from the
mere existence of one parameter.

Sources: Lin, Antoneli and Wang, §2.1, paragraph following Definition 2.5 (generic single
block); the simple-zero criterion is derived here from the product rule. -/
theorem unique_block_of_simple_zero {κ : Type*} [Fintype κ] {g : κ → ℝ → ℝ} {t : ℝ}
    (hg : ∀ k, DifferentiableAt ℝ (g k) t) (hz : ∏ k, g k t = 0)
    (hs : deriv (fun x ↦ ∏ k, g k x) t ≠ 0) : ∃! k, g k t = 0 := by
  classical
  obtain ⟨k, _, hk⟩ := prod_eq_zero_iff.mp hz
  refine ⟨k, hk, ?_⟩
  intro j hj
  by_contra hne
  apply hs
  rw [deriv_fun_finsetProd (fun i _ ↦ hg i)]
  apply Finset.sum_eq_zero
  intro i _
  have hprod : ∏ a ∈ univ.erase i, g a t = 0 := by
    by_cases hik : k = i
    · subst i
      exact Finset.prod_eq_zero (mem_erase.mpr ⟨hne, mem_univ j⟩) hj
    · exact Finset.prod_eq_zero (mem_erase.mpr ⟨hik, mem_univ k⟩) hk
  simp [hprod]

/-- For a finite family of differentiable one-parameter block signals, for Lebesgue-almost
all vectors of independent constant offsets, every zero of their shifted product belongs
to exactly one factor. The exceptional set is independent of the input parameter: the
conclusion holds simultaneously for all real inputs.

Sources: Lin, Antoneli and Wang, §2.1, paragraph following Definition 2.5. This precise
notion of genericity in factor-value space is derived here by the null-image theorem. -/
theorem ae_unique_vanishing_block {κ : Type*} [Fintype κ] (g : κ → ℝ → ℝ)
    (hg : ∀ i, Differentiable ℝ (g i)) : ∀ᵐ c : κ → ℝ, ∀ t,
      (∏ i, (g i t - c i)) = 0 → ∃! i, g i t - c i = 0 := by
  classical
  have pair (i j : κ) : ∀ᵐ c : κ → ℝ, i ≠ j → ∀ t, g i t = c i → g j t ≠ c j := by
    by_cases hij : i = j
    · simp [hij]
    let Φ (v : κ → ℝ) (k : κ) := if k = i then g i (v i) else if k = j then g j (v i) else v k
    let P := {v : κ → ℝ | v j = 0}
    have hp : volume P = 0 := Measure.pi_eval_preimage_null (fun _ : κ ↦ volume)
      (i := j) (s := {0}) (measure_singleton (0 : ℝ))
    have hΦ : Differentiable ℝ Φ := by
      apply differentiable_pi.mpr
      intro k
      by_cases hi : k = i
      · simp only [Φ, ite_eq_left hi]
        fun_prop
      · by_cases hj : k = j
        · simp only [Φ, ite_eq_right hi, ite_eq_left hj]
          exact (hg j).comp (differentiable_apply i)
        · simp only [Φ, ite_eq_right hi, ite_eq_right hj]
          exact differentiable_apply k
    have hnull := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      hΦ.differentiableOn hp
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with c hc
    intro _ t hi hj
    apply hc
    let v := Function.update (Function.update c i t) j 0
    refine ⟨v, by simp [P, v], ?_⟩
    funext k
    by_cases hki : k = i <;> by_cases hkj : k = j <;>
      simp_all [Φ, v, Function.update_of_ne]
  have hall := ae_all_iff.mpr fun i ↦ ae_all_iff.mpr (pair i)
  filter_upwards [hall] with c hc
  intro t hz
  obtain ⟨i, _, hi⟩ := prod_eq_zero_iff.mp hz
  refine ⟨i, hi, ?_⟩
  intro j hj
  by_contra hn
  exact hc j i hn t (sub_eq_zero.mp hj) (sub_eq_zero.mp hi)

end MetaMathlibExt.Matrix
