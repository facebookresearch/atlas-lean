/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
import Domains.Biology.Dynamics.PlanarStability
import MathlibExt.Analysis.ODE.GatedOrthantInvariance
import MathlibExt.LinearAlgebra.Matrix.MetzlerDecayCertificate
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Extinction for a closed SEIR model with exposed-stage transmission and quarantine

For positive total population `N`, positive contact, progression, recovery and mortality
rates and a nonnegative quarantine rate, the exposed and infected compartments of the
seven-compartment SEIR model with exposed-stage transmission and susceptible quarantine of
Ben Fredj and Chérif tend to zero along every solution on `[0, ∞)` with nonnegative initial
compartments summing to `N` when the basic reproduction number `R₀ = ρ(F V⁻¹)` is below one
(`tendsto_zero_of_R0_lt_one`). Since `S ≤ N` along such solutions, the infected subsystem is
bounded above by the linear Metzler system `F - V`, whose Perron root is negative when
`R₀ < 1`; a positive left Perron vector then gives an exponentially decaying linear Lyapunov
function.

Source: H. Ben Fredj and F. Chérif, "Novel Corona virus disease infection in Tunisia:
mathematical model and the impact of the quarantine strategy", arXiv:2004.10321 (2020),
Section 2 and Sections 3.2–3.3, https://doi.org/10.48550/arXiv.2004.10321.
-/

@[expose] public section

namespace WantedExt.Biology.SEIRQuarantineExtinctionWanted

open Filter Topology
open scoped Matrix

/-- For real parameters and x=(S,E,I,E_r,R,D,Q), set c=(λ₁/N)SE+(λ₂/N)SI, with division by zero
equal to zero. The field sends x to (−c−λ₃S, c−(α₁+α₂)E, α₁E−(β₁+β₂)I, α₂E, β₁I, β₂I, λ₃S).
Source: Ben Fredj and Chérif (2020), Section 2. -/
noncomputable def field (N lambda1 lambda2 lambda3 alpha1 alpha2 beta1 beta2 : ℝ)
    (x : Fin 7 → ℝ) : Fin 7 → ℝ :=
  ![-(lambda1 / N) * x 0 * x 1 - (lambda2 / N) * x 0 * x 2 - lambda3 * x 0,
    (lambda1 / N) * x 0 * x 1 + (lambda2 / N) * x 0 * x 2 - (alpha1 + alpha2) * x 1,
    alpha1 * x 1 - (beta1 + beta2) * x 2,
    alpha2 * x 1,
    beta1 * x 2,
    beta2 * x 2,
    lambda3 * x 0]

/-- **Extinction below the reproduction threshold.** For the closed SEIR model with
exposed-stage transmission and susceptible quarantine, all contact, progression, recovery and
mortality rates are positive, while the quarantine rate may be zero. Every global solution
with nonnegative initial compartments and total population `N` satisfies `E(t) → 0` and
`I(t) → 0` if `R₀ < 1`. Assume N>0.

For infected coordinates `(E, I)` at `S = N`, the new-infection and transfer matrices are
`F = [[lambda1, lambda2], [0, 0]]` and
`V = [[alpha1 + alpha2, 0], [-alpha1, beta1 + beta2]]`. The threshold hypothesis is that the
spectral radius of F V⁻¹ is less than one.

Source: H. Ben Fredj and F. Chérif (2020), arXiv:2004.10321v1, §2, equation (2) (model), and §3.2,
Theorem 3 (extinction below threshold). The extension from the strictly positive initial
susceptible, exposed and infected populations in (4) to nonnegative initial populations is derived
here. The source is a preprint; no published version is listed. -/
public theorem tendsto_zero_of_R0_lt_one (N lambda1 lambda2 lambda3 alpha1 alpha2 beta1 beta2 : ℝ)
    (hN : 0 < N) (hlambda1 : 0 < lambda1) (hlambda2 : 0 < lambda2) (hlambda3 : 0 ≤ lambda3)
    (halpha1 : 0 < alpha1) (halpha2 : 0 < alpha2) (hbeta1 : 0 < beta1) (hbeta2 : 0 < beta2)
    (x : ℝ → Fin 7 → ℝ)
    (hsolution : IsIntegralCurveOn x
      (fun _ => field N lambda1 lambda2 lambda3 alpha1 alpha2 beta1 beta2) (Set.Ici 0))
    (hinitial : ∀ j : Fin 7, 0 ≤ x 0 j) (hpopulation : ∑ j : Fin 7, x 0 j = N)
    (hR0 : MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0
      (!![lambda1, lambda2; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ)
      !![alpha1 + alpha2, 0; -alpha1, beta1 + beta2] < 1) :
    Tendsto (fun t => x t 1) atTop (𝓝 0) ∧ Tendsto (fun t => x t 2) atTop (𝓝 0) := by
  -- Next-generation matrices and basic positivity facts.
  set F : Matrix (Fin 2) (Fin 2) ℝ := !![lambda1, lambda2; 0, 0]
  set V : Matrix (Fin 2) (Fin 2) ℝ := !![alpha1 + alpha2, 0; -alpha1, beta1 + beta2]
  set W : Matrix (Fin 2) (Fin 2) ℝ := F - V
  have ha : 0 < alpha1 + alpha2 := add_pos halpha1 halpha2
  have hb : 0 < beta1 + beta2 := add_pos hbeta1 hbeta2
  -- Component equations of the field.
  have hf0 : ∀ y : Fin 7 → ℝ, field N lambda1 lambda2 lambda3 alpha1 alpha2 beta1 beta2 y 0 =
      -(lambda1 / N) * y 0 * y 1 - (lambda2 / N) * y 0 * y 2 - lambda3 * y 0 :=
    fun y => rfl
  have hf1 : ∀ y : Fin 7 → ℝ, field N lambda1 lambda2 lambda3 alpha1 alpha2 beta1 beta2 y 1 =
      (lambda1 / N) * y 0 * y 1 + (lambda2 / N) * y 0 * y 2 - (alpha1 + alpha2) * y 1 :=
    fun y => rfl
  have hf2 : ∀ y : Fin 7 → ℝ, field N lambda1 lambda2 lambda3 alpha1 alpha2 beta1 beta2 y 2 =
      alpha1 * y 1 - (beta1 + beta2) * y 2 := fun y => rfl
  have hf3 : ∀ y : Fin 7 → ℝ, field N lambda1 lambda2 lambda3 alpha1 alpha2 beta1 beta2 y 3 =
      alpha2 * y 1 := fun y => rfl
  have hf4 : ∀ y : Fin 7 → ℝ, field N lambda1 lambda2 lambda3 alpha1 alpha2 beta1 beta2 y 4 =
      beta1 * y 2 := fun y => rfl
  have hf5 : ∀ y : Fin 7 → ℝ, field N lambda1 lambda2 lambda3 alpha1 alpha2 beta1 beta2 y 5 =
      beta2 * y 2 := fun y => rfl
  have hf6 : ∀ y : Fin 7 → ℝ, field N lambda1 lambda2 lambda3 alpha1 alpha2 beta1 beta2 y 6 =
      lambda3 * y 0 := fun y => rfl
  -- Entries of `F`, `V`, `W = F - V` and `-V`.
  have hF00 : F 0 0 = lambda1 := rfl
  have hF01 : F 0 1 = lambda2 := rfl
  have hF10 : F 1 0 = 0 := rfl
  have hF11 : F 1 1 = 0 := rfl
  have hV01 : V 0 1 = 0 := rfl
  have hV10 : V 1 0 = -alpha1 := rfl
  have hW00 : W 0 0 = lambda1 - (alpha1 + alpha2) := rfl
  have hW01 : W 0 1 = lambda2 := by
    have e : W 0 1 = lambda2 - 0 := rfl
    rwa [sub_zero] at e
  have hW10 : W 1 0 = alpha1 := by
    have e : W 1 0 = 0 - -alpha1 := rfl
    rwa [sub_neg_eq_add, zero_add] at e
  have hW11 : W 1 1 = -(beta1 + beta2) := by
    have e : W 1 1 = 0 - (beta1 + beta2) := rfl
    rwa [zero_sub] at e
  have hneg00 : (-V) 0 0 = -(alpha1 + alpha2) := rfl
  have hneg01 : (-V) 0 1 = 0 := by
    have e : (-V) 0 1 = -(0 : ℝ) := rfl
    rwa [neg_zero] at e
  have hneg10 : (-V) 1 0 = alpha1 := by
    have e : (-V) 1 0 = -(-alpha1) := rfl
    rwa [neg_neg] at e
  have hneg11 : (-V) 1 1 = -(beta1 + beta2) := rfl
  -- `F` is entrywise nonnegative.
  have hFnn : ∀ i j, 0 ≤ F i j := by
    intro i j
    fin_cases i <;> fin_cases j
    · change 0 ≤ F 0 0; rw [hF00]; exact hlambda1.le
    · change 0 ≤ F 0 1; rw [hF01]; exact hlambda2.le
    · change 0 ≤ F 1 0; rw [hF10]
    · change 0 ≤ F 1 1; rw [hF11]
  -- `V` is a nonsingular M-matrix: a Z-matrix with Hurwitz negation (trace/det criterion).
  have hVmm : V.IsNonsingularMMatrix := by
    refine ⟨?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · change V 0 1 ≤ 0; rw [hV01]
      · change V 1 0 ≤ 0; rw [hV10]; exact neg_nonpos.mpr halpha1.le
      · exact absurd rfl hij
    · rw [MathlibExt.Biology.Dynamics.PlanarStability.isHurwitz_iff_trace_neg_and_det_pos]
      constructor
      · rw [Matrix.trace_fin_two, hneg00, hneg11]
        linarith [ha, hb]
      · rw [Matrix.det_fin_two, hneg00, hneg01, hneg10, hneg11, zero_mul, sub_zero,
          neg_mul_neg]
        exact mul_pos ha hb
  -- Below threshold, the linearized infected subsystem is Hurwitz.
  have hHur : W.IsHurwitz :=
    (MathlibExt.Biology.Epidemiology.NextGenerationMatrix.isHurwitz_sub_iff_R0_lt_one hFnn
      hVmm).2 hR0
  -- `W` is Metzler with irreducible support, so it has a Perron root with positive vectors.
  have hWmetz : ∀ i j, i ≠ j → 0 ≤ W i j := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · change 0 ≤ W 0 1; rw [hW01]; exact hlambda2.le
    · change 0 ≤ W 1 0; rw [hW10]; exact halpha1.le
    · exact absurd rfl hij
  have hWirr : MetaMathlibExt.Matrix.IsSupportIrreducible W :=
    MetaMathlibExt.Matrix.IsSupportIrreducible.of_forall_ne_zero (by
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · change W 0 1 ≠ 0; rw [hW01]; exact ne_of_gt hlambda2
      · change W 1 0 ≠ 0; rw [hW10]; exact ne_of_gt halpha1
      · exact absurd rfl hij)
  obtain ⟨r, u, v, hu, hv, hWv, huW⟩ := hWirr.exists_perron hWmetz
  -- The Perron root is negative since it is an eigenvalue of a Hurwitz matrix.
  have hv0 : v ≠ 0 := fun h => (hv 0).ne' (by simp [h])
  have hmem : (r : ℂ) ∈ spectrum ℂ (W.map (algebraMap ℝ ℂ)) :=
    MetaMathlibExt.Matrix.mem_spectrum_of_mulVec_eq_smul hv0 hWv
  have hrneg : r < 0 := by
    have h := hHur (r : ℂ) hmem
    rwa [Complex.ofReal_re] at h
  -- The field is smooth, hence Lipschitz on every closed ball.
  have hcontDiff : ContDiff ℝ 1 (field N lambda1 lambda2 lambda3 alpha1 alpha2 beta1 beta2) := by
    refine contDiff_pi.2 fun i => ?_
    fin_cases i
    · change ContDiff ℝ 1 fun x : Fin 7 → ℝ =>
        -(lambda1 / N) * x 0 * x 1 - (lambda2 / N) * x 0 * x 2 - lambda3 * x 0
      fun_prop
    · change ContDiff ℝ 1 fun x : Fin 7 → ℝ =>
        (lambda1 / N) * x 0 * x 1 + (lambda2 / N) * x 0 * x 2 - (alpha1 + alpha2) * x 1
      fun_prop
    · change ContDiff ℝ 1 fun x : Fin 7 → ℝ => alpha1 * x 1 - (beta1 + beta2) * x 2
      fun_prop
    · change ContDiff ℝ 1 fun x : Fin 7 → ℝ => alpha2 * x 1
      fun_prop
    · change ContDiff ℝ 1 fun x : Fin 7 → ℝ => beta1 * x 2
      fun_prop
    · change ContDiff ℝ 1 fun x : Fin 7 → ℝ => beta2 * x 2
      fun_prop
    · change ContDiff ℝ 1 fun x : Fin 7 → ℝ => lambda3 * x 0
      fun_prop
  -- Solutions stay in the nonnegative orthant: the field points inward on each face.
  have hnonneg : ∀ t : ℝ, 0 ≤ t → ∀ j, 0 ≤ x t j := by
    have hI : Set.OrdConnected (Set.Ici (0 : ℝ)) := by infer_instance
    have hf : ∀ s ∈ Set.Ici (0 : ℝ), ∀ u ∈ Set.Ici (0 : ℝ), s ≤ u → ∀ R : ℝ, ∃ L,
        ∀ t ∈ Set.Icc s u, LipschitzOnWith L ((fun _ => field N lambda1 lambda2 lambda3
          alpha1 alpha2 beta1 beta2) t) (Metric.closedBall 0 R) := by
      intro s hs u hu hsu R
      obtain ⟨L, hL⟩ := (hcontDiff.contDiffOn
        (s := Metric.closedBall (0 : Fin 7 → ℝ) R)).exists_lipschitzOnWith one_ne_zero
        (convex_closedBall _ _) (isCompact_closedBall _ _)
      exact ⟨L, fun t _ => hL⟩
    have hin : ∀ t ∈ Set.Ici (0 : ℝ), ∀ y : Fin 7 → ℝ, (∀ j, 0 ≤ y j) → ∀ j, y j = 0 →
        0 ≤ (fun _ => field N lambda1 lambda2 lambda3 alpha1 alpha2 beta1 beta2) t y j := by
      intro t ht y hy j hj
      fin_cases j
      · change 0 ≤ field N lambda1 lambda2 lambda3 alpha1 alpha2 beta1 beta2 y 0
        rw [hf0 y]
        have hj0 : y 0 = 0 := hj
        rw [hj0]
        simp
      · change 0 ≤ field N lambda1 lambda2 lambda3 alpha1 alpha2 beta1 beta2 y 1
        rw [hf1 y]
        have hj1 : y 1 = 0 := hj
        rw [hj1]
        simp only [mul_zero, sub_zero, zero_add]
        exact mul_nonneg (mul_nonneg (div_nonneg hlambda2.le hN.le) (hy 0)) (hy 2)
      · change 0 ≤ field N lambda1 lambda2 lambda3 alpha1 alpha2 beta1 beta2 y 2
        rw [hf2 y]
        have hj2 : y 2 = 0 := hj
        rw [hj2]
        simp only [mul_zero, sub_zero]
        exact mul_nonneg halpha1.le (hy 1)
      · change 0 ≤ field N lambda1 lambda2 lambda3 alpha1 alpha2 beta1 beta2 y 3
        rw [hf3 y]
        exact mul_nonneg halpha2.le (hy 1)
      · change 0 ≤ field N lambda1 lambda2 lambda3 alpha1 alpha2 beta1 beta2 y 4
        rw [hf4 y]
        exact mul_nonneg hbeta1.le (hy 2)
      · change 0 ≤ field N lambda1 lambda2 lambda3 alpha1 alpha2 beta1 beta2 y 5
        rw [hf5 y]
        exact mul_nonneg hbeta2.le (hy 2)
      · change 0 ≤ field N lambda1 lambda2 lambda3 alpha1 alpha2 beta1 beta2 y 6
        rw [hf6 y]
        exact mul_nonneg hlambda3 (hy 0)
    intro t ht
    exact MathlibExt.Analysis.ODE.preserves_nonnegative_of_lipschitzOnWith_of_inward
      hI hf hin (fun s hs => hsolution s hs) (Set.mem_Ici.2 le_rfl) hinitial t
      (Set.mem_Ici.2 ht) ht
  -- The total population is conserved: the field sums to zero.
  have hsum0 : ∀ y : Fin 7 → ℝ,
      ∑ j, field N lambda1 lambda2 lambda3 alpha1 alpha2 beta1 beta2 y j = 0 := by
    intro y
    rw [Fin.sum_univ_seven, hf0 y, hf1 y, hf2 y, hf3 y, hf4 y, hf5 y, hf6 y]
    ring
  have hderiv0 : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt (fun s => ∑ j, x s j) 0 (Set.Ici 0) t := by
    intro t ht
    have h := hsolution t ht
    rw [hasDerivWithinAt_pi] at h
    have hsum : HasDerivWithinAt (fun s => ∑ j, x s j)
        (∑ j, field N lambda1 lambda2 lambda3 alpha1 alpha2 beta1 beta2 (x t) j)
        (Set.Ici 0) t :=
      HasDerivWithinAt.fun_sum (fun j _ => h j)
    rw [hsum0 (x t)] at hsum
    exact hsum
  have hcons : ∀ t : ℝ, 0 ≤ t → ∑ j, x t j = N := by
    intro t ht
    have h := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
      hderiv0 (fun _ _ => by simp) (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht)
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h
    rw [hpopulation] at h
    exact h
  -- Hence susceptibles never exceed the total population.
  have hSle : ∀ t : ℝ, 0 ≤ t → x t 0 ≤ N := by
    intro t ht
    have h1 : x t 0 ≤ ∑ j, x t j :=
      Finset.single_le_sum (fun j _ => hnonneg t ht j) (Finset.mem_univ 0)
    rw [hcons t ht] at h1
    exact h1
  -- Two-sided derivatives at interior times.
  have hxderiv : ∀ t : ℝ, 1 ≤ t → HasDerivAt x
      (field N lambda1 lambda2 lambda3 alpha1 alpha2 beta1 beta2 (x t)) t := by
    intro t ht
    exact (hsolution t (Set.mem_Ici.2 (le_trans zero_le_one ht))).hasDerivAt
      (Ici_mem_nhds (lt_of_lt_of_le zero_lt_one ht))
  -- The infected subsystem as a two-dimensional curve with its derivative.
  set y : ℝ → Fin 2 → ℝ := fun t => ![x t 1, x t 2]
  have hy0 : ∀ t : ℝ, y t 0 = x t 1 := fun t => rfl
  have hy1 : ∀ t : ℝ, y t 1 = x t 2 := fun t => rfl
  set x'v : ℝ → Fin 2 → ℝ := fun t =>
    ![field N lambda1 lambda2 lambda3 alpha1 alpha2 beta1 beta2 (x t) 1,
      field N lambda1 lambda2 lambda3 alpha1 alpha2 beta1 beta2 (x t) 2]
  have hx'v0 : ∀ t : ℝ, x'v t 0 =
      field N lambda1 lambda2 lambda3 alpha1 alpha2 beta1 beta2 (x t) 1 := fun t => rfl
  have hx'v1 : ∀ t : ℝ, x'v t 1 =
      field N lambda1 lambda2 lambda3 alpha1 alpha2 beta1 beta2 (x t) 2 := fun t => rfl
  have hEderiv : ∀ t : ℝ, 1 ≤ t → HasDerivAt (fun t => x t 1)
      (field N lambda1 lambda2 lambda3 alpha1 alpha2 beta1 beta2 (x t) 1) t :=
    fun t ht => hasDerivAt_pi.1 (hxderiv t ht) 1
  have hIderiv : ∀ t : ℝ, 1 ≤ t → HasDerivAt (fun t => x t 2)
      (field N lambda1 lambda2 lambda3 alpha1 alpha2 beta1 beta2 (x t) 2) t :=
    fun t ht => hasDerivAt_pi.1 (hxderiv t ht) 2
  have hyderiv : ∀ t : ℝ, 1 ≤ t → HasDerivAt y (x'v t) t := by
    intro t ht
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · change HasDerivAt (fun s => x s 1)
        (field N lambda1 lambda2 lambda3 alpha1 alpha2 beta1 beta2 (x t) 1) t
      exact hEderiv t ht
    · change HasDerivAt (fun s => x s 2)
        (field N lambda1 lambda2 lambda3 alpha1 alpha2 beta1 beta2 (x t) 2) t
      exact hIderiv t ht
  have hy_nonneg : ∀ t : ℝ, 1 ≤ t → ∀ i, 0 ≤ y t i := by
    intro t ht i
    fin_cases i
    · change 0 ≤ y t 0; rw [hy0 t]; exact hnonneg t (le_trans zero_le_one ht) 1
    · change 0 ≤ y t 1; rw [hy1 t]; exact hnonneg t (le_trans zero_le_one ht) 2
  -- Since `S / N ≤ 1`, the infected derivatives are bounded by the linear system `W`.
  have hSNle : ∀ t : ℝ, 1 ≤ t → x t 0 / N ≤ 1 :=
    fun t ht => (div_le_one₀ hN).2 (hSle t (le_trans zero_le_one ht))
  have hF1le : ∀ t : ℝ, 1 ≤ t →
      (lambda1 / N) * x t 0 * x t 1 + (lambda2 / N) * x t 0 * x t 2 -
        (alpha1 + alpha2) * x t 1 ≤
        (lambda1 - (alpha1 + alpha2)) * x t 1 + lambda2 * x t 2 := by
    intro t ht
    have hE0 := hnonneg t (le_trans zero_le_one ht) 1
    have hI0 := hnonneg t (le_trans zero_le_one ht) 2
    have hSN : x t 0 * N⁻¹ ≤ 1 := by
      have h := hSNle t ht
      rwa [div_eq_mul_inv] at h
    have e1 : (lambda1 / N) * x t 0 * x t 1 ≤ lambda1 * x t 1 := by
      have h : lambda1 * x t 1 * (x t 0 * N⁻¹) ≤ lambda1 * x t 1 * 1 :=
        mul_le_mul_of_nonneg_left hSN (mul_nonneg hlambda1.le hE0)
      have heq : (lambda1 / N) * x t 0 * x t 1
          = lambda1 * x t 1 * (x t 0 * N⁻¹) := by
        rw [div_eq_mul_inv]; ring
      rw [heq]
      rwa [mul_one] at h
    have e2 : (lambda2 / N) * x t 0 * x t 2 ≤ lambda2 * x t 2 := by
      have h : lambda2 * x t 2 * (x t 0 * N⁻¹) ≤ lambda2 * x t 2 * 1 :=
        mul_le_mul_of_nonneg_left hSN (mul_nonneg hlambda2.le hI0)
      have heq : (lambda2 / N) * x t 0 * x t 2
          = lambda2 * x t 2 * (x t 0 * N⁻¹) := by
        rw [div_eq_mul_inv]; ring
      rw [heq]
      rwa [mul_one] at h
    linarith [e1, e2]
  -- The Lyapunov inequality along the curve.
  have hle : ∀ t : ℝ, 1 ≤ t → u ⬝ᵥ x'v t ≤ u ⬝ᵥ (W *ᵥ y t) := by
    intro t ht
    have h1 : u 0 * (field N lambda1 lambda2 lambda3 alpha1 alpha2 beta1 beta2 (x t) 1) ≤
        u 0 * ((lambda1 - (alpha1 + alpha2)) * x t 1 + lambda2 * x t 2) :=
      mul_le_mul_of_nonneg_left (by rw [hf1 (x t)]; exact hF1le t ht) (hu 0).le
    have h2 : u 1 * (field N lambda1 lambda2 lambda3 alpha1 alpha2 beta1 beta2 (x t) 2) =
        u 1 * (alpha1 * x t 1 + -(beta1 + beta2) * x t 2) := by
      rw [hf2 (x t)]; ring
    have hmid : u ⬝ᵥ x'v t = u 0 *
        (field N lambda1 lambda2 lambda3 alpha1 alpha2 beta1 beta2 (x t) 1) +
        u 1 * (field N lambda1 lambda2 lambda3 alpha1 alpha2 beta1 beta2 (x t) 2) := by
      simp only [dotProduct, Fin.sum_univ_two, hx'v0, hx'v1]
    have hRHS : u ⬝ᵥ (W *ᵥ y t) =
        u 0 * ((lambda1 - (alpha1 + alpha2)) * x t 1 + lambda2 * x t 2) +
        u 1 * (alpha1 * x t 1 + -(beta1 + beta2) * x t 2) := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, hy0, hy1, hW00, hW01, hW10,
        hW11]
    rw [hmid, hRHS]
    exact add_le_add h1 (le_of_eq h2)
  -- Exponential decay of the Lyapunov function at rate `-r`.
  have hr : r ≤ -(-r) := by rw [neg_neg]
  have hdecay : ∀ t : ℝ, 1 ≤ t →
      u ⬝ᵥ y t ≤ Real.exp (-(-r * (t - 1))) * u ⬝ᵥ y 1 := fun t ht =>
    MetaMathlibExt.Matrix.dotProduct_le_exp_mul_of_vecMul_eq_smul (fun i => (hu i).le) huW
      hr hyderiv hy_nonneg hle ht
  have hu0 : 0 < u 0 := hu 0
  have hu1 : 0 < u 1 := hu 1
  have hEbound : ∀ t : ℝ, 1 ≤ t →
      x t 1 ≤ u ⬝ᵥ y 1 / u 0 * Real.exp (-(-r * (t - 1))) := by
    intro t ht
    have hdt := hdecay t ht
    have hdt2 : u 0 * x t 1 + u 1 * x t 2
        ≤ Real.exp (-(-r * (t - 1))) * u ⬝ᵥ y 1 := by
      have e : u ⬝ᵥ y t = u 0 * x t 1 + u 1 * x t 2 := by
        simp only [dotProduct, Fin.sum_univ_two, hy0, hy1]
      rwa [e] at hdt
    have hnn : 0 ≤ u 1 * x t 2 :=
      mul_nonneg (hu 1).le (hnonneg t (le_trans zero_le_one ht) 2)
    have hle1 : u 0 * x t 1 ≤ Real.exp (-(-r * (t - 1))) * u ⬝ᵥ y 1 :=
      le_trans (le_add_of_nonneg_right hnn) hdt2
    calc x t 1 ≤ Real.exp (-(-r * (t - 1))) * u ⬝ᵥ y 1 / u 0 :=
          (le_div_iff₀ hu0).2 (by rw [mul_comm (x t 1)]; exact hle1)
      _ = u ⬝ᵥ y 1 / u 0 * Real.exp (-(-r * (t - 1))) := by ring
  have hIbound : ∀ t : ℝ, 1 ≤ t →
      x t 2 ≤ u ⬝ᵥ y 1 / u 1 * Real.exp (-(-r * (t - 1))) := by
    intro t ht
    have hdt := hdecay t ht
    have hdt2 : u 0 * x t 1 + u 1 * x t 2
        ≤ Real.exp (-(-r * (t - 1))) * u ⬝ᵥ y 1 := by
      have e : u ⬝ᵥ y t = u 0 * x t 1 + u 1 * x t 2 := by
        simp only [dotProduct, Fin.sum_univ_two, hy0, hy1]
      rwa [e] at hdt
    have hnn : 0 ≤ u 0 * x t 1 :=
      mul_nonneg (hu 0).le (hnonneg t (le_trans zero_le_one ht) 1)
    have hle1 : u 1 * x t 2 ≤ Real.exp (-(-r * (t - 1))) * u ⬝ᵥ y 1 :=
      le_trans (le_add_of_nonneg_left hnn) hdt2
    calc x t 2 ≤ Real.exp (-(-r * (t - 1))) * u ⬝ᵥ y 1 / u 1 :=
          (le_div_iff₀ hu1).2 (by rw [mul_comm (x t 2)]; exact hle1)
      _ = u ⬝ᵥ y 1 / u 1 * Real.exp (-(-r * (t - 1))) := by ring
  -- The exponential bounds tend to zero.
  have hc : 0 < -r := neg_pos.mpr hrneg
  have h1exp : Filter.Tendsto (fun t : ℝ => -r * (t - 1)) Filter.atTop Filter.atTop :=
    Filter.Tendsto.congr (fun t => by simp [sub_eq_add_neg])
      ((Filter.tendsto_atTop_add_const_right Filter.atTop (-1) Filter.tendsto_id).const_mul_atTop
        hc)
  have h2exp := Real.tendsto_exp_neg_atTop_nhds_zero.comp h1exp
  have hlimE : Tendsto (fun t => u ⬝ᵥ y 1 / u 0 * Real.exp (-(-r * (t - 1)))) atTop (𝓝 0) := by
    simpa [Function.comp_def, mul_zero] using h2exp.const_mul (u ⬝ᵥ y 1 / u 0)
  have hlimI : Tendsto (fun t => u ⬝ᵥ y 1 / u 1 * Real.exp (-(-r * (t - 1)))) atTop (𝓝 0) := by
    simpa [Function.comp_def, mul_zero] using h2exp.const_mul (u ⬝ᵥ y 1 / u 1)
  -- Squeeze both infected compartments to zero.
  have hEtend : Tendsto (fun t => x t 1) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlimE
      (Filter.eventually_atTop.2 ⟨1, fun t ht => hnonneg t (le_trans zero_le_one ht) 1⟩)
      (Filter.eventually_atTop.2 ⟨1, fun t ht => hEbound t ht⟩)
  have hItend : Tendsto (fun t => x t 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlimI
      (Filter.eventually_atTop.2 ⟨1, fun t ht => hnonneg t (le_trans zero_le_one ht) 2⟩)
      (Filter.eventually_atTop.2 ⟨1, fun t ht => hIbound t ht⟩)
  exact ⟨hEtend, hItend⟩

end WantedExt.Biology.SEIRQuarantineExtinctionWanted
