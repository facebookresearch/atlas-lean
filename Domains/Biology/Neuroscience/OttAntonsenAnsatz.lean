/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.Analysis.ODE.MaximalSolution

/-!
# Forward solutions of the Ott–Antonsen ansatz equation

For real `K`, `Λ`, `Ω`, a continuous `r : ℝ → ℂ`, a frequency `w` with `w.im ≤ 0`, and an
initial state strictly inside the unit disk, the ansatz equation driven by `K * r + Λ` has a
solution on `[0, ∞)` that stays strictly in that disk. Uniqueness on `[0, ∞)` does not require
an a priori bound on the competing solution. Derivatives are taken within `[0, ∞)`, including
at the initial time.

The squared norm equation avoids dividing by the radius at zero. An integrating factor
makes the gap from the unit circle, multiplied by that positive factor, nondecreasing.
Compact continuation then gives forward existence.

## References

* Edward Ott and Thomas M. Antonsen, *Low dimensional behavior of large systems of globally
  coupled oscillators*, Chaos 18 (2008), 037113-1–037113-6, https://doi.org/10.1063/1.2930766.
  See §III, Eq. (6) (p. 037113-2), Eq. (9) and the complex-frequency correction in the
  same section (p. 037113-3), and §IV.B, Eq. (13) for the driven rotating frame (p. 037113-4).
* `MathlibExt.Analysis.ODE.MaximalSolution` supplies `ode_maximal_solution_exit_compact`:
  Gerald Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in
  Mathematics 140, American Mathematical Society, 2012, §2.4, Theorem 2.13, Lemma 2.14 and
  Corollaries 2.15–2.16.
-/

open Complex Filter Metric Set Topology
open scoped NNReal
open MathlibExt.Analysis.ODE.MaximalSolutionWanted (ode_maximal_solution_exit_compact)

namespace WantedExt.Biology.Neuroscience.OttAntonsenWanted

@[expose] public section

/-- The right-hand side of the ansatz equation (6) in the rotating frame, for a (possibly
complex) frequency `w` and forcing `F`: `-(1/2)(F α² - F̄) - i (w - Ω) α`. -/
noncomputable def ansatzField (Ω : ℝ) (w F α : ℂ) : ℂ :=
  -(1 / 2) * (F * α ^ 2 - (starRingEnd ℂ) F) - I * (w - Ω) * α

end

end WantedExt.Biology.Neuroscience.OttAntonsenWanted

namespace Domains.Biology.Neuroscience.OttAntonsenAnsatz

open WantedExt.Biology.Neuroscience.OttAntonsenWanted

@[expose] public section

/-- **Damping and rotation in the ansatz field.** The frequency contributes a real term
proportional to `w.im` and a rotation at the real detuning `w.re - Ω`, in addition to the
forcing term. -/
theorem ansatzField_eq_damping_add (Ω : ℝ) (w F z : ℂ) :
    ansatzField Ω w F z =
      ((w.im : ℂ) - I * ((w.re - Ω : ℝ) : ℂ)) * z +
        ((starRingEnd ℂ) F - F * z ^ 2) / 2 := by
  have hfreq : -I * (w - Ω) = (w.im : ℂ) - I * ((w.re - Ω : ℝ) : ℂ) := by
    calc
      _ = -I * ((w.re - Ω : ℝ) : ℂ) - (w.im : ℂ) * (I * I) := by
        conv_lhs => rw [← Complex.re_add_im w]
        push_cast
        ring
      _ = _ := by rw [I_mul_I]; ring
  rw [ansatzField, sub_eq_add_neg, ← neg_mul, ← neg_mul, hfreq]
  ring

private theorem ansatzField_radial (Ω : ℝ) (w F z : ℂ) :
    2 * ((starRingEnd ℂ) z * ansatzField Ω w F z).re =
      (1 - ‖z‖ ^ 2) * (F * z).re + 2 * w.im * ‖z‖ ^ 2 := by
  have hz : (starRingEnd ℂ) z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.conj_mul', Complex.ofReal_pow]
  have hprod : (starRingEnd ℂ) z * ansatzField Ω w F z =
      ((w.im : ℂ) - I * ((w.re - Ω : ℝ) : ℂ)) * ((‖z‖ ^ 2 : ℝ) : ℂ) +
        ((1 / 2 : ℝ) : ℂ) * ((starRingEnd ℂ) (F * z) - (F * z) * ((‖z‖ ^ 2 : ℝ) : ℂ)) := by
    rw [ansatzField_eq_damping_add, map_mul, ← hz]
    push_cast
    ring
  rw [hprod]
  simp only [add_re, mul_re, sub_re, ofReal_re, ofReal_im, I_re, I_im, conj_re,
    mul_zero, zero_mul, sub_zero]
  ring

private theorem ansatzField_lipschitz_box (Ω : ℝ) (w : ℂ) {F : ℝ → ℂ} (hF : Continuous F)
    (a b R : ℝ) (hR : 0 ≤ R) :
    ∃ L : ℝ≥0, ∀ t ∈ Icc a b,
      LipschitzOnWith L (ansatzField Ω w (F t)) (closedBall 0 R) := by
  obtain ⟨M, hM, hbound⟩ := (isCompact_Icc.image_of_continuousOn hF.continuousOn).isBounded
    |>.exists_pos_norm_le
  let A : ℂ := (w.im : ℂ) - I * ((w.re - Ω : ℝ) : ℂ)
  let L : ℝ≥0 := ⟨‖A‖ + M * R, by positivity⟩
  refine ⟨L, fun t ht ↦ LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x hx y hy
  have hxR : ‖x‖ ≤ R := mem_closedBall_zero_iff.mp hx
  have hyR : ‖y‖ ≤ R := mem_closedBall_zero_iff.mp hy
  have hFbound : ‖F t‖ ≤ M := hbound _ (mem_image_of_mem F ht)
  have hsum : ‖x + y‖ ≤ R + R := (norm_add_le x y).trans (add_le_add hxR hyR)
  have hdiff : ansatzField Ω w (F t) x - ansatzField Ω w (F t) y =
      (A - F t * (x + y) / 2) * (x - y) := by
    rw [ansatzField_eq_damping_add, ansatzField_eq_damping_add]
    dsimp [A]
    ring
  rw [dist_eq_norm, dist_eq_norm, hdiff, norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  calc
    ‖A - F t * (x + y) / 2‖ ≤ ‖A‖ + ‖F t * (x + y) / 2‖ := norm_sub_le _ _
    _ = ‖A‖ + ‖F t‖ * ‖x + y‖ / 2 := by
      rw [norm_div, norm_mul, ← Complex.ofReal_ofNat, Complex.norm_real, Real.norm_ofNat]
    _ ≤ ‖A‖ + M * (R + R) / 2 := by gcongr
    _ = ‖A‖ + M * R := by ring
    _ = (L : ℝ) := rfl

private theorem ansatz_norm_lt_one_on_Icc (Ω : ℝ) (w : ℂ) (hw : w.im ≤ 0)
    {F α : ℝ → ℂ} (hF : Continuous F) {T : ℝ} (hT : 0 ≤ T) (h₀ : ‖α 0‖ < 1)
    (hα : ∀ t ∈ Icc 0 T, HasDerivAt α (ansatzField Ω w (F t) (α t)) t) : ‖α T‖ < 1 := by
  let gap : ℝ → ℝ := fun t ↦ 1 - ‖α t‖ ^ 2
  have hgap₀ : 0 < gap 0 := by dsimp [gap]; nlinarith [norm_nonneg (α 0)]
  have hαc : ContinuousOn α (Icc 0 T) := fun t ht ↦ (hα t ht).continuousAt.continuousWithinAt
  -- Clamp the coefficient to the compact time interval to obtain a globally continuous primitive.
  let rate : ℝ → ℝ := fun t ↦ (F t * α t).re
  have hrate : ContinuousOn rate (Icc 0 T) := continuous_re.continuousOn.comp
    (hF.continuousOn.mul hαc) (mapsTo_univ _ _)
  let clamp : ℝ → ℝ := fun t ↦ max 0 (min t T)
  have hclampC : Continuous clamp := continuous_const.max (continuous_id.min continuous_const)
  have hclampMem (t : ℝ) : clamp t ∈ Icc 0 T :=
    ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩
  have hclampEq {t : ℝ} (ht : t ∈ Icc 0 T) : clamp t = t := by
    dsimp [clamp]
    rw [min_eq_left ht.2, max_eq_right ht.1]
  let p : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, rate (clamp s)
  have hcont : Continuous (rate ∘ clamp) := hrate.comp_continuous hclampC hclampMem
  have hp (t : ℝ) : HasDerivAt p (rate (clamp t)) t :=
    (hcont.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hintegrating (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivAt (fun s ↦ Real.exp (p s) * gap s)
        (Real.exp (p t) * (-(2 * w.im) * ‖α t‖ ^ 2)) t := by
    have hrad := (hα t ht).norm_sq
    rw [Complex.inner, mul_comm (ansatzField Ω w (F t) (α t)), ansatzField_radial] at hrad
    have hg := hrad.const_sub (1 : ℝ)
    have he := (hp t).exp
    rw [hclampEq ht] at he
    convert he.mul hg using 1
    dsimp [gap, rate]
    ring
  have hmono : MonotoneOn (fun s ↦ Real.exp (p s) * gap s) (Icc 0 T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
      (f' := fun t ↦ Real.exp (p t) * (-(2 * w.im) * ‖α t‖ ^ 2)) ?_ ?_ ?_
    · exact fun t ht ↦ (hintegrating t ht).continuousAt.continuousWithinAt
    · exact fun t ht ↦ (hintegrating t (interior_subset ht)).hasDerivWithinAt
    · intro t _
      have hdamp : 0 ≤ -(2 * w.im) := by linarith
      exact mul_nonneg (Real.exp_pos _).le (mul_nonneg hdamp (sq_nonneg _))
  have hpos : 0 < Real.exp (p T) * gap T :=
    (mul_pos (Real.exp_pos _) hgap₀).trans_le (hmono ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT)
  have hgapT : 0 < gap T := pos_of_mul_pos_right hpos (Real.exp_pos _).le
  dsimp [gap] at hgapT
  nlinarith [norm_nonneg (α T)]

/-- **For continuous `r` and `Im w ≤ 0`, the open unit disk is forward invariant** (Ott and
Antonsen 2008, Eq. (9)). Let `K, Λ, Ω` be real, let
`r : ℝ → ℂ` be continuous, and let `w` be a frequency with `Im w ≤ 0` and `‖α₀‖ < 1`. Then the
ansatz equation `α' = ansatzField Ω w (K r(t) + Λ) α` has a solution `α` on `[0, ∞)` with
`α 0 = α₀` (derivative within `[0, ∞)` at every `t ≥ 0`, one-sided at `0`), it satisfies
`‖α t‖ < 1` for all `t ≥ 0`, and any other such solution agrees with it on `[0, ∞)`.

Source: Ott and Antonsen (2008), Eq. (9) and Section III. -/
theorem exists_unique_ansatz_solution (K Λ Ω : ℝ) (r : ℝ → ℂ) (hr : Continuous r)
    (w α₀ : ℂ) (hw : w.im ≤ 0) (hα₀ : ‖α₀‖ < 1) :
    ∃ α : ℝ → ℂ, α 0 = α₀ ∧
      (∀ t, 0 ≤ t → HasDerivWithinAt α (ansatzField Ω w (K * r t + Λ) (α t)) (Set.Ici 0) t) ∧
      (∀ t, 0 ≤ t → ‖α t‖ < 1) ∧
      ∀ β : ℝ → ℂ, β 0 = α₀ →
        (∀ t, 0 ≤ t → HasDerivWithinAt β (ansatzField Ω w (K * r t + Λ) (β t)) (Set.Ici 0) t) →
        ∀ t, 0 ≤ t → β t = α t := by
  let F : ℝ → ℂ := fun t ↦ K * r t + Λ
  let f : ℝ × ℂ → ℂ := fun p ↦ ansatzField Ω w (F p.1) p.2
  have hF : Continuous F := (continuous_const.mul hr).add continuous_const
  have hf : Continuous f := by
    have hc : Continuous (fun p : ℝ × ℂ ↦ F p.1) := hF.comp continuous_fst
    have hx : Continuous (fun p : ℝ × ℂ ↦ p.2) := continuous_snd
    exact (continuous_const.mul ((hc.mul (hx.pow 2)).sub
      (continuous_conj.comp hc))).sub (continuous_const.mul hx)
  obtain ⟨J, α, hinit, _, hJ₀, hJint, hsol, hexit⟩ :=
    ode_maximal_solution_exit_compact univ f 0 α₀ isOpen_univ (mem_univ _) hf.continuousOn (by
      intro p _
      let R := ‖p.2‖ + 1
      obtain ⟨L, hL⟩ := ansatzField_lipschitz_box Ω w hF (p.1 - 1) (p.1 + 1) R (by
        dsimp [R]; positivity)
      have hpball : p.2 ∈ ball (0 : ℂ) R := by
        rw [mem_ball, dist_zero_right]
        exact lt_add_one _
      have hball : closedBall (0 : ℂ) R ∈ 𝓝 p.2 :=
        mem_of_superset (isOpen_ball.mem_nhds hpball) ball_subset_closedBall
      refine ⟨L, Icc (p.1 - 1) (p.1 + 1) ×ˢ closedBall 0 R,
        prod_mem_nhds (Icc_mem_nhds (sub_lt_self _ zero_lt_one) (lt_add_one _)) hball, ?_⟩
      intro t x y hx hy
      exact (hL t hx.1.1).dist_le_mul x hx.1.2 y hy.1.2)
  have hαder (t : ℝ) (ht : t ∈ J) : HasDerivAt α (ansatzField Ω w (F t) (α t)) t := (hsol t ht).2
  have hαdisk (t : ℝ) (ht : t ∈ J) (h₀t : 0 ≤ t) : ‖α t‖ < 1 :=
    ansatz_norm_lt_one_on_Icc Ω w hw hF h₀t (by rwa [hinit])
      (fun s hs ↦ hαder s (hJint 0 hJ₀ t ht hs))
  have hall (t : ℝ) (ht : 0 ≤ t) : t ∈ J := by
    by_contra hnot
    have hub (s : ℝ) (hs : s ∈ J) : s ≤ t := by
      by_contra! hlt
      exact hnot (hJint 0 hJ₀ s hs ⟨ht, hlt.le⟩)
    let C : Set (ℝ × ℂ) := Icc 0 t ×ˢ closedBall 0 1
    have hC : IsCompact C := isCompact_Icc.prod (isCompact_closedBall _ _)
    obtain ⟨c, hc, hout⟩ := (hexit C hC (subset_univ _)).1
    have hm : max 0 c ∈ J := by
      rcases le_total 0 c with h | h
      · rwa [max_eq_right h]
      · rwa [max_eq_left h]
    exact hout _ hm (le_max_right _ _)
      ⟨⟨le_max_left _ _, hub _ hm⟩, mem_closedBall_zero_iff.mpr (hαdisk _ hm (le_max_left _ _)).le⟩
  have hαwithin (t : ℝ) (ht : 0 ≤ t) :
      HasDerivWithinAt α (ansatzField Ω w (F t) (α t)) (Ici 0) t :=
    (hαder t (hall t ht)).hasDerivWithinAt
  refine ⟨α, hinit, hαwithin, fun t ht ↦ hαdisk t (hall t ht) ht, ?_⟩
  intro β hβ₀ hβ T hT
  have hβc : ContinuousOn β (Icc 0 T) := fun s hs ↦
    ((hβ s hs.1).mono Icc_subset_Ici_self).continuousWithinAt
  have hαc : ContinuousOn α (Icc 0 T) := fun s hs ↦
    ((hαwithin s hs.1).mono Icc_subset_Ici_self).continuousWithinAt
  obtain ⟨R₀, _, hR₀⟩ := (isCompact_Icc.image_of_continuousOn hβc).isBounded.exists_pos_norm_le
  let R := max R₀ 1
  obtain ⟨L, hL⟩ := ansatzField_lipschitz_box Ω w hF 0 T R (zero_le_one.trans (le_max_right _ _))
  have heq : EqOn β α (Icc 0 T) := ODE_solution_unique_of_mem_Icc_right
    (v := fun s ↦ ansatzField Ω w (F s)) (s := fun _ ↦ closedBall 0 R)
    (fun s hs ↦ hL s (Ico_subset_Icc_self hs))
    hβc (fun s hs ↦ (hβ s hs.1).mono (Ici_subset_Ici.mpr hs.1))
    (fun s hs ↦ mem_closedBall_zero_iff.mpr
      ((hR₀ _ (mem_image_of_mem β (Ico_subset_Icc_self hs))).trans (le_max_left _ _)))
    hαc (fun s hs ↦ (hαwithin s hs.1).mono (Ici_subset_Ici.mpr hs.1))
    (fun s hs ↦ mem_closedBall_zero_iff.mpr
      ((hαdisk s (hall s hs.1) hs.1).le.trans (le_max_right _ _)))
    (hβ₀.trans hinit.symm)
  exact heq ⟨hT, le_rfl⟩

end

end Domains.Biology.Neuroscience.OttAntonsenAnsatz
