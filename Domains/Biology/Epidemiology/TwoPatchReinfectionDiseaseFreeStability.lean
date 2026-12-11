/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.ODE.Basic
import MathlibExt.Analysis.ODE.LinearizedStability
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import MathlibExt.Algebra.Polynomial.RouthHurwitzCubic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue


/-!
# Disease-free stability of the two-patch reinfection model

The definitions
`WantedExt.Biology.TwoPatchReinfectionDiseaseFreeStabilityWanted.R0u`,
`WantedExt.Biology.TwoPatchReinfectionDiseaseFreeStabilityWanted.R0r`,
`WantedExt.Biology.TwoPatchReinfectionDiseaseFreeStabilityWanted.field` and
`WantedExt.Biology.TwoPatchReinfectionDiseaseFreeStabilityWanted.diseaseFree`
specify the reproduction numbers, six-compartment vector field and disease-free state.

The private helpers listed below extend forward curves across zero, establish the
Hurwitz conditions for the infected, post-recovery and population blocks, and apply
conditional linearized decay after changing to infected, post-recovery and population
coordinates. Population conservation makes the modified total-population equation agree
with the original curves. Bounds for the linear coordinate maps transfer exponential
decay to the original metric.

* `WantedExt.Biology.TwoPatchReinfectionDiseaseFreeStabilityWanted.extend_forward`
* `WantedExt.Biology.TwoPatchReinfectionDiseaseFreeStabilityWanted.hurwitz_two`
* `WantedExt.Biology.TwoPatchReinfectionDiseaseFreeStabilityWanted.hurwitz_blocks`
* `WantedExt.Biology.TwoPatchReinfectionDiseaseFreeStabilityWanted.Index`
* `WantedExt.Biology.TwoPatchReinfectionDiseaseFreeStabilityWanted.infectedMatrix`
* `WantedExt.Biology.TwoPatchReinfectionDiseaseFreeStabilityWanted.postMatrix`
* `WantedExt.Biology.TwoPatchReinfectionDiseaseFreeStabilityWanted.populationMatrix`
* `WantedExt.Biology.TwoPatchReinfectionDiseaseFreeStabilityWanted.jacobian`
* `WantedExt.Biology.TwoPatchReinfectionDiseaseFreeStabilityWanted.term`
* `WantedExt.Biology.TwoPatchReinfectionDiseaseFreeStabilityWanted.term_deriv`
* `WantedExt.Biology.TwoPatchReinfectionDiseaseFreeStabilityWanted.remainder`
* `WantedExt.Biology.TwoPatchReinfectionDiseaseFreeStabilityWanted.remainder_deriv`
* `WantedExt.Biology.TwoPatchReinfectionDiseaseFreeStabilityWanted.linearRemainderField`
* `WantedExt.Biology.TwoPatchReinfectionDiseaseFreeStabilityWanted.linearRemainderField_deriv`
* `WantedExt.Biology.TwoPatchReinfectionDiseaseFreeStabilityWanted.total_conserved`
* `WantedExt.Biology.TwoPatchReinfectionDiseaseFreeStabilityWanted.project`
* `WantedExt.Biology.TwoPatchReinfectionDiseaseFreeStabilityWanted.jacobian_hurwitz`
* `WantedExt.Biology.TwoPatchReinfectionDiseaseFreeStabilityWanted.reconstruct`
* `WantedExt.Biology.TwoPatchReinfectionDiseaseFreeStabilityWanted.reconstruct_project`
* `WantedExt.Biology.TwoPatchReinfectionDiseaseFreeStabilityWanted.transformedField`
* `WantedExt.Biology.TwoPatchReinfectionDiseaseFreeStabilityWanted.transformedField_deriv`
* `WantedExt.Biology.TwoPatchReinfectionDiseaseFreeStabilityWanted.project_deriv`
* `WantedExt.Biology.TwoPatchReinfectionDiseaseFreeStabilityWanted.comparison`
* `WantedExt.Biology.TwoPatchReinfectionDiseaseFreeStabilityWanted.model_decay`

## Main results

* [WantedExt.Biology.TwoPatchReinfectionDiseaseFreeStabilityWanted.diseaseFree_locallyAsymptoticallyStable](https://doi.org/10.48550/arXiv.1907.08887):
  under positive birth/death, recovery and movement rates, nonnegative transmission and
  reinfection rates, positive balanced steady-state susceptibles and the three threshold
  inequalities, forward integral curves starting sufficiently close in the nonnegative
  region of fixed total population remain close and converge to the disease-free state.
  Both reproduction numbers being less than one imply the three inequalities.

Sources: J. G. Calvo, A. Hernández, M. A. Porter and F. Sanchez,
"A two-patch epidemic model with nonlinear reinfection", arXiv:1907.08887 (2019),
Section 2 and Lemma 3.1 (Section 3.1),
https://doi.org/10.48550/arXiv.1907.08887.
-/

public section

@[expose] public noncomputable section

namespace WantedExt.Biology.TwoPatchReinfectionDiseaseFreeStabilityWanted

open Filter Topology
open scoped Matrix

def R0u (βu μu γu : ℝ) : ℝ := βu / (μu + γu)

def R0r (βr μr γr : ℝ) : ℝ := βr / (μr + γr)

def field (μu μr βu βr γu γr ρu ρr δur δru : ℝ) (x : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![μu * (x 0 + x 1 + x 2) - βu * (x 1 / (x 0 + x 1 + x 2)) * x 0 - μu * x 0 +
      δru * x 3 - δur * x 0,
    βu * (x 1 / (x 0 + x 1 + x 2)) * x 0 - (μu + γu) * x 1 +
      ρu * (x 1 / (x 0 + x 1 + x 2)) * x 2 + δru * x 4 - δur * x 1,
    γu * x 1 - ρu * (x 1 / (x 0 + x 1 + x 2)) * x 2 - μu * x 2 +
      δru * x 5 - δur * x 2,
    μr * (x 3 + x 4 + x 5) - βr * (x 4 / (x 3 + x 4 + x 5)) * x 3 - μr * x 3 +
      δur * x 0 - δru * x 3,
    βr * (x 4 / (x 3 + x 4 + x 5)) * x 3 - (μr + γr) * x 4 +
      ρr * (x 4 / (x 3 + x 4 + x 5)) * x 5 + δur * x 1 - δru * x 4,
    γr * x 4 - ρr * (x 4 / (x 3 + x 4 + x 5)) * x 5 - μr * x 5 +
      δur * x 2 - δru * x 5]

def diseaseFree (SuStar SrStar : ℝ) : Fin 6 → ℝ :=
  ![SuStar, 0, 0, SrStar, 0, 0]

private theorem extend_forward {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (x : ℝ → E)
    (hx : ∀ t, 0 ≤ t → HasDerivWithinAt x (f (x t)) (Set.Ici 0) t) :
    ∃ y : ℝ → E, (∀ t, 0 ≤ t → y t = x t) ∧
      ∀ t, 0 ≤ t → HasDerivAt y (f (y t)) t := by
  let y : ℝ → E := fun t => if 0 ≤ t then x t else x 0 + t • f (x 0)
  have heq (t : ℝ) (ht : 0 ≤ t) : y t = x t := by simp [y, ht]
  refine ⟨y, heq, ?_⟩
  intro t ht
  rw [heq t ht]
  by_cases hzero : t = 0
  · subst t
    have hr : HasDerivWithinAt y (f (x 0)) (Set.Ici 0) 0 :=
      (hx 0 le_rfl).congr heq (heq 0 le_rfl)
    have hl : HasDerivWithinAt y (f (x 0)) (Set.Iic 0) 0 := by
      have hline : HasDerivAt (fun s : ℝ => x 0 + s • f (x 0)) (f (x 0)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (f (x 0))).const_add (x 0)
      apply hline.hasDerivWithinAt.congr _ (by simp [y])
      intro s hs
      by_cases hs0 : s = 0
      · simp [hs0, y]
      · simp [y, not_le.mpr (lt_of_le_of_ne hs hs0)]
    apply (hr.union hl).hasDerivAt
    simpa only [Set.Ici_union_Iic] using (Filter.univ_mem : Set.univ ∈ 𝓝 (0 : ℝ))
  · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm hzero)
    have hd := (hx t ht).hasDerivAt (Ici_mem_nhds htpos)
    apply hd.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds htpos] with s hs using heq s hs.le

private theorem hurwitz_two (A : Matrix (Fin 2) (Fin 2) ℝ)
    (htrace : A 0 0 + A 1 1 < 0)
    (hdet : 0 < A 0 0 * A 1 1 - A 0 1 * A 1 0) : A.IsHurwitz := by
  intro z hz
  have hfactor : (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) z -
      A.map (algebraMap ℝ ℂ)).det = z ^ 2 + ((-(A 0 0 + A 1 1) : ℝ) : ℂ) * z +
        ((A 0 0 * A 1 1 - A 0 1 * A 1 0 : ℝ) : ℂ) := by
    simp [Algebra.algebraMap_eq_smul_one, Matrix.det_fin_two]
    ring
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    not_not, hfactor] at hz
  exact ((Polynomial.isHurwitz_monicQuadratic_iff (-(A 0 0 + A 1 1))
    (A 0 0 * A 1 1 - A 0 1 * A 1 0)).2 ⟨by linarith, hdet⟩) z (by simpa using hz)
private theorem hurwitz_blocks {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι ι ℝ) (B : Matrix κ ι ℝ) (D : Matrix κ κ ℝ)
    (hA : A.IsHurwitz) (hD : D.IsHurwitz) : (Matrix.fromBlocks A 0 B D).IsHurwitz := by
  intro z hz
  have hfactor : (algebraMap ℂ (Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) z -
      (Matrix.fromBlocks A 0 B D).map (algebraMap ℝ ℂ)).det =
      (algebraMap ℂ (Matrix ι ι ℂ) z - A.map (algebraMap ℝ ℂ)).det *
        (algebraMap ℂ (Matrix κ κ ℂ) z - D.map (algebraMap ℝ ℂ)).det := by
    have heq : algebraMap ℂ (Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) z -
        (Matrix.fromBlocks A 0 B D).map (algebraMap ℝ ℂ) =
        Matrix.fromBlocks (algebraMap ℂ (Matrix ι ι ℂ) z - A.map (algebraMap ℝ ℂ))
          0 (-B.map (algebraMap ℝ ℂ))
          (algebraMap ℂ (Matrix κ κ ℂ) z - D.map (algebraMap ℝ ℂ)) := by
      ext i j
      cases i <;> cases j <;> simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply]
    rw [heq, Matrix.det_fromBlocks_zero₁₂]
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    not_not, hfactor] at hz
  rcases mul_eq_zero.mp hz with hz | hz
  · apply hA z
    rwa [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
  · apply hD z
    rwa [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]

private abbrev Index := Fin 2 ⊕ (Fin 2 ⊕ Fin 2)
private def infectedMatrix (μu μr βu βr γu γr δur δru : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![βu - μu - γu - δur, δru; δur, βr - μr - γr - δru]
private def postMatrix (μu μr δur δru : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-μu - δur, δru; δur, -μr - δru]
private def populationMatrix (δur δru : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-δur - δru, δru; 0, -1]
private def jacobian (μu μr βu βr γu γr δur δru : ℝ) : Matrix Index Index ℝ :=
  Matrix.fromBlocks (infectedMatrix μu μr βu βr γu γr δur δru) 0
    (fun i j => Sum.elim (fun k => !![γu, 0; 0, γr] k j) (fun _ => 0) i)
    (Matrix.fromBlocks (postMatrix μu μr δur δru) 0 0 (populationMatrix δur δru))
private def term (a b N : ℝ) (i j : Index) (L : (Index → ℝ) →L[ℝ] ℝ)
    (y : Index → ℝ) : ℝ := (y i / (N + L y)) * (a * y i + b * y j)
private theorem term_deriv (a b N : ℝ) (hN : N ≠ 0) (i j : Index)
    (L : (Index → ℝ) →L[ℝ] ℝ) : HasFDerivAt (term a b N i j L) (0 : (Index → ℝ) →L[ℝ] ℝ) 0 := by
  have hn : DifferentiableAt ℝ (fun y : Index → ℝ => N + L y) 0 := by fun_prop
  have hi : DifferentiableAt ℝ (fun y : Index → ℝ => y i) 0 := by fun_prop
  have hp : DifferentiableAt ℝ (fun y : Index → ℝ => y i / (N + L y)) 0 := by
    have hinv := ((hasDerivAt_id (N + L 0)).inv (by simpa using hN)).differentiableAt.comp 0 hn
    convert hi.mul hinv using 1
    ext y; simp [div_eq_mul_inv]
  have hq : DifferentiableAt ℝ (fun y : Index → ℝ => a * y i + b * y j) 0 := by fun_prop
  convert hp.hasFDerivAt.mul hq.hasFDerivAt using 1 <;> first | rfl | simp
private def remainder (βu βr ρu ρr Su Sr : ℝ) (y : Index → ℝ) : Index → ℝ :=
  let iu : Index := Sum.inl 0
  let ir : Index := Sum.inl 1
  let tu : Index := Sum.inr (Sum.inl 0)
  let tr : Index := Sum.inr (Sum.inl 1)
  let L : (Index → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (Sum.inr (Sum.inr 0))
  let K : (Index → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (Sum.inr (Sum.inr 1)) - L
  Sum.elim (fun i => ![term (-βu) (ρu - βu) Su iu tu L y,
    term (-βr) (ρr - βr) Sr ir tr K y] i)
    (Sum.elim (fun i => ![term 0 (-ρu) Su iu tu L y,
      term 0 (-ρr) Sr ir tr K y] i) (fun _ => 0))
private theorem remainder_deriv (βu βr ρu ρr Su Sr : ℝ) (hSu : Su ≠ 0) (hSr : Sr ≠ 0) :
    HasFDerivAt (remainder βu βr ρu ρr Su Sr)
      (0 : (Index → ℝ) →L[ℝ] (Index → ℝ)) 0 := by
  have hcomp : ∀ i, HasFDerivAt (fun y => remainder βu βr ρu ρr Su Sr y i)
      (0 : (Index → ℝ) →L[ℝ] ℝ) 0 := by
    intro i
    cases i with
    | inl i =>
      fin_cases i
      · simpa [remainder] using term_deriv (-βu) (ρu - βu) Su hSu
          (Sum.inl 0) (Sum.inr (Sum.inl 0)) (ContinuousLinearMap.proj (Sum.inr (Sum.inr 0)))
      · simpa [remainder] using term_deriv (-βr) (ρr - βr) Sr hSr
          (Sum.inl 1) (Sum.inr (Sum.inl 1))
          (ContinuousLinearMap.proj (Sum.inr (Sum.inr 1)) -
            ContinuousLinearMap.proj (Sum.inr (Sum.inr 0)))
    | inr i =>
      cases i with
      | inl i =>
        fin_cases i
        · simpa [remainder] using term_deriv 0 (-ρu) Su hSu
            (Sum.inl 0) (Sum.inr (Sum.inl 0)) (ContinuousLinearMap.proj (Sum.inr (Sum.inr 0)))
        · simpa [remainder] using term_deriv 0 (-ρr) Sr hSr
            (Sum.inl 1) (Sum.inr (Sum.inl 1))
            (ContinuousLinearMap.proj (Sum.inr (Sum.inr 1)) -
              ContinuousLinearMap.proj (Sum.inr (Sum.inr 0)))
      | inr i =>
        simpa [remainder] using
          hasFDerivAt_const (𝕜 := ℝ) (E := Index → ℝ) (0 : ℝ) (0 : Index → ℝ)
  convert ((hasFDerivAt_pi (𝕜 := ℝ)).mpr hcomp) using 1
  ext y i; simp
private def linearRemainderField (μu μr βu βr γu γr ρu ρr δur δru Su Sr : ℝ)
    (y : Index → ℝ) : Index → ℝ :=
  jacobian μu μr βu βr γu γr δur δru *ᵥ y + remainder βu βr ρu ρr Su Sr y
private theorem linearRemainderField_deriv (μu μr βu βr γu γr ρu ρr δur δru Su Sr : ℝ)
    (hSu : Su ≠ 0) (hSr : Sr ≠ 0) :
    HasFDerivAt (linearRemainderField μu μr βu βr γu γr ρu ρr δur δru Su Sr)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (jacobian μu μr βu βr γu γr δur δru)))
      0 := by
  let L := LinearMap.toContinuousLinearMap (Matrix.toLin' (jacobian μu μr βu βr γu γr δur δru))
  simpa [linearRemainderField, L] using
    L.hasFDerivAt.add (remainder_deriv βu βr ρu ρr Su Sr hSu hSr)
private theorem total_conserved (μu μr βu βr γu γr ρu ρr δur δru : ℝ)
    (x : ℝ → Fin 6 → ℝ)
    (hx : ∀ t, 0 ≤ t → HasDerivAt x (field μu μr βu βr γu γr ρu ρr δur δru (x t)) t)
    (t : ℝ) (ht : 0 ≤ t) : ∑ i, x t i = ∑ i, x 0 i := by
  have hd (s : ℝ) (hs : 0 ≤ s) : HasDerivAt (fun s => ∑ i, x s i) 0 s := by
    have h := HasDerivAt.fun_sum (u := Finset.univ)
      (fun i _ => hasDerivAt_pi.mp (hx s hs) i)
    convert h using 1
    simp [field, Fin.sum_univ_succ]
    ring
  have hc : ContinuousOn (fun s => ∑ i, x s i) (Set.Icc 0 t) :=
    fun s hs => (hd s hs.1).continuousAt.continuousWithinAt
  exact constant_of_has_deriv_right_zero hc
    (fun s hs => (hd s hs.1).hasDerivWithinAt) t ⟨ht, le_rfl⟩
private def project (Su Sr : ℝ) (x : Fin 6 → ℝ) : Index → ℝ :=
  Sum.elim (fun i => ![x 1, x 4] i)
    (Sum.elim (fun i => ![x 2, x 5] i)
      (fun i => ![x 0 + x 1 + x 2 - Su, (∑ j, x j) - (Su + Sr)] i))
private theorem jacobian_hurwitz (μu μr βu βr γu γr δur δru : ℝ)
    (hμu : 0 < μu) (hμr : 0 < μr) (hγu : 0 < γu) (hγr : 0 < γr)
    (hδur : 0 < δur) (hδru : 0 < δru)
    (hu : R0u βu μu γu < 1 + δur / (μu + γu))
    (hr : R0r βr μr γr < 1 + δru / (μr + γr))
    (hdet : (δur / (μu + γu)) * (δru / (μr + γr)) <
      (R0u βu μu γu - 1 - δur / (μu + γu)) *
        (R0r βr μr γr - 1 - δru / (μr + γr))) :
    (jacobian μu μr βu βr γu γr δur δru).IsHurwitz := by
  have hdu := add_pos hμu hγu
  have hdr := add_pos hμr hγr
  have hau : βu - μu - γu - δur < 0 := by
    have h := (div_lt_iff₀ hdu).mp hu
    rw [add_mul, one_mul, div_mul_cancel₀ _ hdu.ne'] at h
    linarith
  have har : βr - μr - γr - δru < 0 := by
    have h := (div_lt_iff₀ hdr).mp hr
    rw [add_mul, one_mul, div_mul_cancel₀ _ hdr.ne'] at h
    linarith
  have heu : R0u βu μu γu - 1 - δur / (μu + γu) =
      (βu - μu - γu - δur) / (μu + γu) := by
    dsimp [R0u]
    field_simp [hdu.ne']
    ring
  have her : R0r βr μr γr - 1 - δru / (μr + γr) =
      (βr - μr - γr - δru) / (μr + γr) := by
    dsimp [R0r]
    field_simp [hdr.ne']
    ring
  rw [heu, her, div_mul_div_comm, div_mul_div_comm,
    div_lt_div_iff_of_pos_right (mul_pos hdu hdr)] at hdet
  apply hurwitz_blocks
  · apply hurwitz_two
    · simpa [infectedMatrix] using add_neg hau har
    · simpa [infectedMatrix, mul_comm] using sub_pos.mpr hdet
  · apply hurwitz_blocks
    · apply hurwitz_two
      · simp [postMatrix]
        linarith
      · simp [postMatrix]
        nlinarith [mul_pos hμu hμr, mul_pos hμu hδru, mul_pos hμr hδur]
    · apply hurwitz_two
      · simp [populationMatrix]
        linarith
      · simp [populationMatrix]
        linarith
private def reconstruct (Su Sr : ℝ) (y : Index → ℝ) : Fin 6 → ℝ :=
  ![Su + y (Sum.inr (Sum.inr 0)) - y (Sum.inl 0) - y (Sum.inr (Sum.inl 0)),
    y (Sum.inl 0), y (Sum.inr (Sum.inl 0)),
    Sr + y (Sum.inr (Sum.inr 1)) - y (Sum.inr (Sum.inr 0)) - y (Sum.inl 1) -
      y (Sum.inr (Sum.inl 1)), y (Sum.inl 1), y (Sum.inr (Sum.inl 1))]
private theorem reconstruct_project (Su Sr : ℝ) (x : Fin 6 → ℝ) :
    reconstruct Su Sr (project Su Sr x) = x := by
  ext i
  fin_cases i <;> simp [reconstruct, project, Fin.sum_univ_succ] <;> ring
private def transformedField (μu μr βu βr γu γr ρu ρr δur δru Su Sr : ℝ)
    (y : Index → ℝ) : Index → ℝ :=
  let F := field μu μr βu βr γu γr ρu ρr δur δru (reconstruct Su Sr y)
  Sum.elim (fun i => ![F 1, F 4] i)
    (Sum.elim (fun i => ![F 2, F 5] i)
      (fun i => ![-(δur + δru) * y (Sum.inr (Sum.inr 0)) + δru * y (Sum.inr (Sum.inr 1)),
        -y (Sum.inr (Sum.inr 1))] i))
private theorem transformedField_deriv (μu μr βu βr γu γr ρu ρr δur δru Su Sr : ℝ)
    (hSu : Su ≠ 0) (hSr : Sr ≠ 0) :
    HasFDerivAt (transformedField μu μr βu βr γu γr ρu ρr δur δru Su Sr)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (jacobian μu μr βu βr γu γr δur δru)))
      0 := by
  have hu : Continuous (fun y : Index → ℝ => Su + y (Sum.inr (Sum.inr 0))) := by fun_prop
  have hr : Continuous
      (fun y : Index → ℝ => Sr + y (Sum.inr (Sum.inr 1)) - y (Sum.inr (Sum.inr 0))) := by
    fun_prop
  have hun : ∀ᶠ y in 𝓝 (0 : Index → ℝ), Su + y (Sum.inr (Sum.inr 0)) ≠ 0 :=
    (isOpen_ne.preimage hu).mem_nhds (by simpa using hSu)
  have hrn : ∀ᶠ y in 𝓝 (0 : Index → ℝ),
      Sr + y (Sum.inr (Sum.inr 1)) - y (Sum.inr (Sum.inr 0)) ≠ 0 :=
    (isOpen_ne.preimage hr).mem_nhds (by simpa using hSr)
  apply (linearRemainderField_deriv
    μu μr βu βr γu γr ρu ρr δur δru Su Sr hSu hSr).congr_of_eventuallyEq
  filter_upwards [hun, hrn] with y hyu hyr
  ext i
  cases i with
  | inl i =>
    fin_cases i <;> simp [transformedField, linearRemainderField, jacobian,
      Matrix.fromBlocks, infectedMatrix, postMatrix, populationMatrix, remainder, term,
      reconstruct, field, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      ring_nf <;> field_simp [hyu, hyr]
  | inr i =>
    cases i with
    | inl i =>
      fin_cases i <;> simp [transformedField, linearRemainderField, jacobian,
        Matrix.fromBlocks, infectedMatrix, postMatrix, populationMatrix, remainder, term,
        reconstruct, field, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
        ring_nf
    | inr i =>
      fin_cases i <;>
        (simp [transformedField, linearRemainderField, jacobian, Matrix.fromBlocks,
          infectedMatrix, postMatrix, populationMatrix, remainder, term, reconstruct, field,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two])
      ring_nf
      simp
private theorem project_deriv (μu μr βu βr γu γr ρu ρr δur δru Su Sr : ℝ)
    (hbal : δur * Su = δru * Sr)
    (x : ℝ → Fin 6 → ℝ)
    (hx : ∀ t, 0 ≤ t → HasDerivAt x (field μu μr βu βr γu γr ρu ρr δur δru (x t)) t)
    (hpop : ∑ i, x 0 i = Su + Sr) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (fun s => project Su Sr (x s))
      (transformedField μu μr βu βr γu γr ρu ρr δur δru Su Sr (project Su Sr (x t))) t := by
  have hn : ∑ i, x t i = Su + Sr :=
    (total_conserved μu μr βu βr γu γr ρu ρr δur δru x hx t ht).trans hpop
  apply hasDerivAt_pi.mpr
  intro i
  have hd := hasDerivAt_pi.mp (hx t ht)
  cases i with
  | inl i =>
    fin_cases i
    · convert hd 1 using 1 <;> simp only [transformedField, reconstruct_project] <;> simp [project]
    · convert hd 4 using 1 <;> simp only [transformedField, reconstruct_project] <;> simp [project]
  | inr i =>
    cases i with
    | inl i =>
      fin_cases i
      · convert hd 2 using 1 <;>
          simp only [transformedField, reconstruct_project] <;> simp [project]
      · convert hd 5 using 1 <;>
          simp only [transformedField, reconstruct_project] <;> simp [project]
    | inr i =>
      fin_cases i
      · have htotal : x t 0 + x t 1 + x t 2 + x t 3 + x t 4 + x t 5 = Su + Sr := by
          simpa [Fin.sum_univ_succ, add_assoc] using hn
        convert (((hd 0).add (hd 1)).add (hd 2)).sub_const Su using 1
        all_goals simp [project, transformedField, hn, field]
        linear_combination -δru * htotal + hbal
      · have h := (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hd i)).sub_const (Su + Sr)
        convert h using 1
        all_goals simp [project, transformedField, hn, field, Fin.sum_univ_succ]
        ring
private theorem comparison (Su Sr : ℝ) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ x : Fin 6 → ℝ,
      ‖project Su Sr x‖ ≤ C * dist x (diseaseFree Su Sr) ∧
        dist x (diseaseFree Su Sr) ≤ D * ‖project Su Sr x‖ := by
  let P0 : (Fin 6 → ℝ) →ₗ[ℝ] (Index → ℝ) :=
    { toFun := project 0 0
      map_add' := by
        intro x y
        ext i
        cases i with
        | inl i => fin_cases i <;> simp [project]
        | inr i =>
          cases i with
          | inl i => fin_cases i <;> simp [project]
          | inr i => fin_cases i <;> simp [project, Fin.sum_univ_succ] <;> ring
      map_smul' := by
        intro c x
        ext i
        cases i with
        | inl i => fin_cases i <;> simp [project]
        | inr i =>
          cases i with
          | inl i => fin_cases i <;> simp [project]
          | inr i => fin_cases i <;> simp [project, Fin.sum_univ_succ] <;> ring }
  let G0 : (Index → ℝ) →ₗ[ℝ] (Fin 6 → ℝ) :=
    { toFun := reconstruct 0 0
      map_add' := by intro x y; ext i; fin_cases i <;> simp [reconstruct] <;> ring
      map_smul' := by intro c x; ext i; fin_cases i <;> simp [reconstruct] <;> ring }
  let P := LinearMap.toContinuousLinearMap P0
  let G := LinearMap.toContinuousLinearMap G0
  obtain ⟨C, hC, hb⟩ := P.bound
  obtain ⟨D, hD, hd⟩ := G.bound
  have heq (x : Fin 6 → ℝ) : P (x - diseaseFree Su Sr) = project Su Sr x := by
    ext i
    cases i with
    | inl i => fin_cases i <;> simp [P, P0, project, diseaseFree, Matrix.vecHead, Matrix.vecTail]
    | inr i =>
      cases i with
      | inl i => fin_cases i <;> simp [P, P0, project, diseaseFree, Matrix.vecHead, Matrix.vecTail]
      | inr i =>
        fin_cases i <;>
          (simp [P, P0, project, diseaseFree, Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail];
            ring)
  have hgeq (x : Fin 6 → ℝ) : G (project Su Sr x) = x - diseaseFree Su Sr := by
    have h : G (project Su Sr x) = reconstruct Su Sr (project Su Sr x) - diseaseFree Su Sr := by
      ext i
      fin_cases i <;> simp [G, G0, reconstruct, diseaseFree] <;> ring
    rw [h, reconstruct_project]
  refine ⟨C, D, hC, hD, ?_⟩
  intro x
  constructor
  · have h := hb (x - diseaseFree Su Sr)
    rwa [heq, ← dist_eq_norm] at h
  · have h := hd (project Su Sr x)
    rwa [hgeq, ← dist_eq_norm] at h
private theorem model_decay (μu μr βu βr γu γr ρu ρr δur δru Su Sr : ℝ)
    (hμu : 0 < μu) (hμr : 0 < μr) (hγu : 0 < γu) (hγr : 0 < γr)
    (hδur : 0 < δur) (hδru : 0 < δru) (hSu : 0 < Su) (hSr : 0 < Sr)
    (hbal : δur * Su = δru * Sr)
    (hu : R0u βu μu γu < 1 + δur / (μu + γu))
    (hr : R0r βr μr γr < 1 + δru / (μr + γr))
    (hdet : (δur / (μu + γu)) * (δru / (μr + γr)) <
      (R0u βu μu γu - 1 - δur / (μu + γu)) *
        (R0r βr μr γr - 1 - δru / (μr + γr))) :
    ∃ r C α : ℝ, 0 < r ∧ 0 < C ∧ 0 < α ∧ ∀ x : ℝ → Fin 6 → ℝ,
      IsIntegralCurveOn x (fun _ => field μu μr βu βr γu γr ρu ρr δur δru) (Set.Ici 0) →
      (∑ i, x 0 i) = Su + Sr → dist (x 0) (diseaseFree Su Sr) < r →
      ∀ t, 0 ≤ t → dist (x t) (diseaseFree Su Sr) ≤
        C * Real.exp (-(α * t)) * dist (x 0) (diseaseFree Su Sr) := by
  have hf : transformedField μu μr βu βr γu γr ρu ρr δur δru Su Sr 0 = 0 := by
    ext i
    cases i with
    | inl i => fin_cases i <;> simp [transformedField, reconstruct, field]
    | inr i =>
      cases i with
      | inl i => fin_cases i <;> simp [transformedField, reconstruct, field]
      | inr i => fin_cases i <;> simp [transformedField]
  obtain ⟨r, C, α, hradius, hC, hα, hdec⟩ :=
    MathlibExt.Analysis.ODE.LinearizedStability.globalSolution_decay_of_hasFDerivAt hf
      (transformedField_deriv μu μr βu βr γu γr ρu ρr δur δru Su Sr hSu.ne' hSr.ne')
      (jacobian_hurwitz μu μr βu βr γu γr δur δru hμu hμr hγu hγr hδur hδru hu hr hdet)
  obtain ⟨A, B, hA, hB, hcompare⟩ := comparison Su Sr
  refine ⟨r / A, B * C * A, α, div_pos hradius hA, mul_pos (mul_pos hB hC) hA, hα, ?_⟩
  intro x hx hpop hinit t ht
  obtain ⟨y, heq, hy⟩ := extend_forward (field μu μr βu βr γu γr ρu ρr δur δru) x hx
  have hpopY : ∑ i, y 0 i = Su + Sr := by rw [heq 0 le_rfl]; exact hpop
  have hproject := fun s hs => project_deriv μu μr βu βr γu γr ρu ρr δur δru Su Sr
    hbal y hy hpopY s hs
  have hzero : ‖project Su Sr (y 0)‖ < r := by
    rw [heq 0 le_rfl]
    have hbound := (hcompare (x 0)).1
    have hlt := (lt_div_iff₀ hA).mp hinit
    nlinarith
  have hbound := hdec (fun s => project Su Sr (y s)) hproject (by simpa using hzero) t ht
  have hinitBound : ‖project Su Sr (y 0)‖ ≤ A * dist (x 0) (diseaseFree Su Sr) := by
    rw [heq 0 le_rfl]
    exact (hcompare (x 0)).1
  calc
    dist (x t) (diseaseFree Su Sr) = dist (y t) (diseaseFree Su Sr) := by rw [heq t ht]
    _ ≤ B * ‖project Su Sr (y t)‖ := (hcompare (y t)).2
    _ ≤ B * (C * Real.exp (-(α * t)) * ‖project Su Sr (y 0)‖) :=
      mul_le_mul_of_nonneg_left (by simpa using hbound) hB.le
    _ ≤ B * (C * Real.exp (-(α * t)) * (A * dist (x 0) (diseaseFree Su Sr))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hinitBound (mul_nonneg hC.le (Real.exp_pos _).le)) hB.le
    _ = B * C * A * Real.exp (-(α * t)) * dist (x 0) (diseaseFree Su Sr) := by ring

/-- **Disease-free stability of the two-patch reinfection model.** For the urban–rural
`S–I–S̃` model with nonlinear reinfection and constant movement, with local reproduction
numbers `R0u = βu / (μu + γu)` and `R0r = βr / (μr + γr)`, if
`R0u < 1 + δur / (μu + γu)`, `R0r < 1 + δru / (μr + γr)` and
`(δur / (μu + γu)) * (δru / (μr + γr)) <
(R0u - 1 - δur / (μu + γu)) * (R0r - 1 - δru / (μr + γr))`,
then the disease-free steady state `(Su*, 0, 0, Sr*, 0, 0)` is Lyapunov stable and
attracts forward integral curves starting from nearby nonnegative states with the same
total population `Su* + Sr*`. Moreover, `R0u < 1` and `R0r < 1` imply the three
inequalities, so the subcritical case is stable.

Positivity of the birth/death and recovery rates, nonnegativity of the transmission and
reinfection rates, positive movement in both directions, positive steady-state
susceptibles and the movement balance `δur * Su* = δru * Sr*` are the source's
standing conditions, made explicit here. Total population is conserved, so stability is
stated within the feasible region of nonnegative states with total `Su* + Sr*`;
stability and attraction are conditional on forward integral curves.

Sources: J. G. Calvo, A. Hernández, M. A. Porter and F. Sanchez,
"A two-patch epidemic model with nonlinear reinfection", arXiv:1907.08887 (2019),
Section 2 and Lemma 3.1 (Section 3.1),
https://doi.org/10.48550/arXiv.1907.08887. -/
public theorem diseaseFree_locallyAsymptoticallyStable
    (μu μr βu βr γu γr ρu ρr δur δru SuStar SrStar : ℝ)
    (hμu : 0 < μu) (hμr : 0 < μr)
    (hγu : 0 < γu) (hγr : 0 < γr)
    (hβu : 0 ≤ βu) (hβr : 0 ≤ βr)
    (hρu : 0 ≤ ρu) (hρr : 0 ≤ ρr)
    (hδur : 0 < δur) (hδru : 0 < δru)
    (hSu : 0 < SuStar) (hSr : 0 < SrStar)
    (hbal : δur * SuStar = δru * SrStar) :
    ((R0u βu μu γu < 1 + δur / (μu + γu) ∧
      R0r βr μr γr < 1 + δru / (μr + γr) ∧
      (δur / (μu + γu)) * (δru / (μr + γr)) <
        (R0u βu μu γu - 1 - δur / (μu + γu)) *
          (R0r βr μr γr - 1 - δru / (μr + γr))) →
      ((∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → Fin 6 → ℝ,
        IsIntegralCurveOn x
          (fun _ => field μu μr βu βr γu γr ρu ρr δur δru) (Set.Ici 0) →
        (∀ i, 0 ≤ x 0 i) ∧ ∑ i, x 0 i = SuStar + SrStar →
        dist (x 0) (diseaseFree SuStar SrStar) < δ →
        ∀ t, 0 ≤ t → dist (x t) (diseaseFree SuStar SrStar) < ε) ∧
      ∃ δ > 0, ∀ x : ℝ → Fin 6 → ℝ,
        IsIntegralCurveOn x
          (fun _ => field μu μr βu βr γu γr ρu ρr δur δru) (Set.Ici 0) →
        (∀ i, 0 ≤ x 0 i) ∧ ∑ i, x 0 i = SuStar + SrStar →
        dist (x 0) (diseaseFree SuStar SrStar) < δ →
        Tendsto x atTop (𝓝 (diseaseFree SuStar SrStar)))) ∧
    ((R0u βu μu γu < 1 ∧ R0r βr μr γr < 1) →
      (R0u βu μu γu < 1 + δur / (μu + γu) ∧
        R0r βr μr γr < 1 + δru / (μr + γr) ∧
        (δur / (μu + γu)) * (δru / (μr + γr)) <
          (R0u βu μu γu - 1 - δur / (μu + γu)) *
            (R0r βr μr γr - 1 - δru / (μr + γr)))) := by
  constructor
  · rintro ⟨hu, hr, hdet⟩
    obtain ⟨r, C, α, hradius, hC, hα, hdec⟩ := model_decay
      μu μr βu βr γu γr ρu ρr δur δru SuStar SrStar
      hμu hμr hγu hγr hδur hδru hSu hSr hbal hu hr hdet
    let K := C + 1
    constructor
    · intro ε hε
      refine ⟨min r (ε / K), lt_min hradius (div_pos hε (by linarith)), ?_⟩
      intro x hx hfeasible hinit t ht
      have hsmall : dist (x 0) (diseaseFree SuStar SrStar) < r :=
        hinit.trans_le (min_le_left _ _)
      have heps : dist (x 0) (diseaseFree SuStar SrStar) < ε / K :=
        hinit.trans_le (min_le_right _ _)
      have he : Real.exp (-(α * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      calc
        dist (x t) (diseaseFree SuStar SrStar) ≤
            C * Real.exp (-(α * t)) * dist (x 0) (diseaseFree SuStar SrStar) :=
          hdec x hx hfeasible.2 hsmall t ht
        _ ≤ C * dist (x 0) (diseaseFree SuStar SrStar) := by
          simpa using mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hC.le)
            ((dist_nonneg : 0 ≤ dist (x 0) (diseaseFree SuStar SrStar)))
        _ < ε := by
          have h := (lt_div_iff₀ (by linarith : 0 < K)).mp heps
          nlinarith [(dist_nonneg : 0 ≤ dist (x 0) (diseaseFree SuStar SrStar))]
    · refine ⟨r, hradius, ?_⟩
      intro x hx hfeasible hinit
      apply tendsto_iff_dist_tendsto_zero.mpr
      apply squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg))
        (by
          filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
          exact hdec x hx hfeasible.2 hinit t ht)
      have he : Tendsto (fun t : ℝ => Real.exp (-(α * t))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hα)
      simpa using (he.const_mul C).mul_const (dist (x 0) (diseaseFree SuStar SrStar))
  · rintro ⟨hRu, hRr⟩
    have hu : 0 < δur / (μu + γu) := div_pos hδur (add_pos hμu hγu)
    have hr : 0 < δru / (μr + γr) := div_pos hδru (add_pos hμr hγr)
    refine ⟨by linarith, by linarith, ?_⟩
    calc
      (δur / (μu + γu)) * (δru / (μr + γr)) <
          (1 + δur / (μu + γu) - R0u βu μu γu) * (δru / (μr + γr)) :=
        mul_lt_mul_of_pos_right (by linarith) hr
      _ < (1 + δur / (μu + γu) - R0u βu μu γu) *
          (1 + δru / (μr + γr) - R0r βr μr γr) :=
        mul_lt_mul_of_pos_left (by linarith) (by linarith)
      _ = (R0u βu μu γu - 1 - δur / (μu + γu)) *
          (R0r βr μr γr - 1 - δru / (μr + γr)) := by ring

end WantedExt.Biology.TwoPatchReinfectionDiseaseFreeStabilityWanted
