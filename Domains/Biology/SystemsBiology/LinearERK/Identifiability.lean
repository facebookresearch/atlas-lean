/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.SystemsBiology.LinearERK.Model
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Identifiability of the linear ERK observations -/

open Set

@[expose] public section

namespace Domains.Biology.SystemsBiology.LinearERK

/-- The coefficient map for the two independent observed equations:
`S₀′ = -k₁ S₀` and `S₁′ = -k₂ S₁ + influx S₀`. The third equation is determined
by conservation. The entries are the two decay rates and the singly modified influx.

Source: Marsh, Dufresne, Byrne and Harrington, [PMC9588486, Eq. (10) and Appendix A.4](https://pmc.ncbi.nlm.nih.gov/articles/PMC9588486/). -/
def coefficients (P : Parameters) : ℝ × ℝ × ℝ := (P.k₁, P.k₂, influx P)

/-- Dividing the singly modified influx by the first rate gives the nonprocessive
fraction `1 - π`. Subtract that fraction from one to recover processivity `π`.
The inverse is interpreted only away from a zero first rate.

Source: Marsh, Dufresne, Byrne and Harrington, [PMC9588486, Eq. (10) and Appendix A.4](https://pmc.ncbi.nlm.nih.gov/articles/PMC9588486/).

This inverse is derived by solving the coefficient of `S₀` in Eq. (10b). -/
noncomputable def fromCoefficients (c : ℝ × ℝ × ℝ) : Parameters :=
  ⟨c.1, c.2.1, 1 - c.2.2 / c.1⟩

/-- The recovered coefficients identify all three reduced parameters whenever the
first rate is nonzero. This algebraic claim alone does not guarantee that the
coefficients can be identified from finite-time observations.

Source: Marsh, Dufresne, Byrne and Harrington, [PMC9588486, Eq. (10) and Appendix A.4](https://pmc.ncbi.nlm.nih.gov/articles/PMC9588486/).

Cancel the nonzero rate in the explicit inverse. -/
theorem fromCoefficients_coefficients (P : Parameters) (h : P.k₁ ≠ 0) :
    fromCoefficients (coefficients P) = P := by
  cases P with
  | mk a b q =>
    change a ≠ 0 at h
    unfold fromCoefficients coefficients influx
    simp [mul_div_cancel_right₀ _ h]

/-- The observation at a given time lists all three concentrations, in increasing
phosphorylation order. For the reduced model the paper approximates the two
complex-inclusive measurements by `S₀` and `S₁` (not checked against the source here).
Conservation fixes `s₂`, so the triple carries the same information as `(S₀, S₁)`.

Source: Marsh, Dufresne, Byrne and Harrington, [PMC9588486, §3.3, §4 and Appendix A.4](https://pmc.ncbi.nlm.nih.gov/articles/PMC9588486/). -/
noncomputable def observe (P : Parameters) (t : ℝ) : ℝ × ℝ × ℝ := (s₀ P t, s₁ P t, s₂ P t)

/-- The prediction map evaluates the observation at an indexed family of scheduled times.
Replicating a time repeats the same exact prediction; preservation of injectivity under
replication is not formalized here.

Source: Marsh, Dufresne, Byrne and Harrington, [PMC9588486, Definition 5 and Proposition 20](https://pmc.ncbi.nlm.nih.gov/articles/PMC9588486/). -/
noncomputable def prediction {ι : Type*} (times : ι → ℝ) (P : Parameters) : ι → ℝ × ℝ × ℝ :=
  fun i => observe P (times i)

private theorem k₁_eq_of_s₀_eq {P Q : Parameters} {t : ℝ} (ht : t ≠ 0)
    (h : s₀ P t = s₀ Q t) : P.k₁ = Q.k₁ := by
  have he := mul_left_cancel₀ (by norm_num : (5 : ℝ) ≠ 0) h
  have h' := mul_right_cancel₀ ht (Real.exp_injective he)
  exact neg_injective h'

private theorem two_roots_of_derivative {a b d e u v : ℝ} (ha : a ≠ 0) (huv : u ≠ v)
    (hu : a * Real.exp (d * u) = b * Real.exp (e * u))
    (hv : a * Real.exp (d * v) = b * Real.exp (e * v)) : d = e ∧ a = b := by
  have H (t : ℝ) (ht : a * Real.exp (d * t) = b * Real.exp (e * t)) :
      a * Real.exp ((d - e) * t) = b := by
    rw [sub_mul, Real.exp_sub, ← mul_div_assoc, ht, mul_div_cancel_right₀ _ (Real.exp_ne_zero _)]
  have he := mul_left_cancel₀ ha ((H u hu).trans (H v hv).symm)
  have ht := Real.exp_injective he
  have hz : (d - e) * (u - v) = 0 := by rw [mul_sub, ht, sub_self]
  have hde := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr huv))
  exact ⟨hde, by simpa [hde] using H u hu⟩

private theorem three_zeros {a b d e t₁ t₂ t₃ : ℝ} (ha : a ≠ 0)
    (h12 : t₁ < t₂) (h23 : t₂ < t₃)
    (h₁ : a * kernel d t₁ - b * kernel e t₁ = 0)
    (h₂ : a * kernel d t₂ - b * kernel e t₂ = 0)
    (h₃ : a * kernel d t₃ - b * kernel e t₃ = 0) : d = e ∧ a = b := by
  let f := fun t => a * kernel d t - b * kernel e t
  let df := fun t => a * Real.exp (d * t) - b * Real.exp (e * t)
  have hd (t : ℝ) : HasDerivAt f (df t) t :=
    ((hasDerivAt_kernel d t).const_mul a).sub ((hasDerivAt_kernel e t).const_mul b)
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  obtain ⟨u, hu, heu⟩ := exists_hasDerivAt_eq_zero h12 hc.continuousOn (h₁.trans h₂.symm)
    (fun t _ => hd t)
  obtain ⟨v, hv, hev⟩ := exists_hasDerivAt_eq_zero h23 hc.continuousOn (h₂.trans h₃.symm)
    (fun t _ => hd t)
  exact two_roots_of_derivative ha (hu.2.trans hv.1).ne (sub_eq_zero.mp heu) (sub_eq_zero.mp hev)

private theorem two_zeros_with_initial {a b d e t u : ℝ} (ha : a ≠ 0) (ht : t ≠ 0)
    (hu : u ≠ 0) (htu : t ≠ u) (h₁ : a * kernel d t - b * kernel e t = 0)
    (h₂ : a * kernel d u - b * kernel e u = 0) : d = e ∧ a = b := by
  have hz : a * kernel d 0 - b * kernel e 0 = 0 := by simp [kernel_zero_time]
  have H {r s : ℝ} (hrs : r < s) (hr : r ≠ 0) (hs : s ≠ 0)
      (h₁ : a * kernel d r - b * kernel e r = 0)
      (h₂ : a * kernel d s - b * kernel e s = 0) : d = e ∧ a = b := by
    rcases lt_or_gt_of_ne hr with hneg | hpos
    · rcases lt_or_gt_of_ne hs with hneg' | hpos'
      · exact three_zeros ha hrs hneg' h₁ h₂ hz
      · exact three_zeros ha hneg hpos' h₁ hz h₂
    · exact three_zeros ha hpos hrs hz h₁ h₂
  rcases lt_or_gt_of_ne htu with h | h
  · exact H h ht hu h₁ h₂
  · exact H h hu ht h₂ h₁

/-- Observations at two distinct nonzero times determine the parameters whenever
`influx P ≠ 0`, which forces `P.k₁ ≠ 0`. The known initial condition supplies
one of the three zeros needed for Rolle's theorem, not an extra measured sample.

Source: Marsh, Dufresne, Byrne and Harrington, [PMC9588486, Proposition 20 and Appendix A.4](https://pmc.ncbi.nlm.nih.gov/articles/PMC9588486/).

This is derived here from the trajectory and the known initial condition. It
uses the difference of the two second rates and covers repeated rates. The
comparison to the cited three-time result was not checked against the source here. -/
theorem eq_of_two_observations {P Q : Parameters} {t u : ℝ}
    (ht : t ≠ 0) (hu : u ≠ 0) (htu : t ≠ u) (hin : influx P ≠ 0)
    (h₁ : observe P t = observe Q t) (h₂ : observe P u = observe Q u) : P = Q := by
  have hfirst : P.k₁ ≠ 0 := fun h => hin (by simp [influx, h])
  have hk := k₁_eq_of_s₀_eq ht (congrArg Prod.fst h₁)
  have H {s : ℝ} (h : observe P s = observe Q s) :
      influx P * kernel (P.k₁ - P.k₂) s - influx Q * kernel (Q.k₁ - Q.k₂) s = 0 := by
    have hs : s₁ P s = s₁ Q s := congrArg (fun z => z.2.1) h
    have hv : s₀ P s = s₀ Q s := by simp [s₀, hk]
    have hp : s₀ P s ≠ 0 := mul_ne_zero (by norm_num) (Real.exp_ne_zero _)
    rw [s₁, s₁, ← hv, mul_assoc, mul_assoc] at hs
    exact sub_eq_zero.mpr (mul_left_cancel₀ hp hs)
  obtain ⟨hd, ha⟩ := two_zeros_with_initial hin ht hu htu (H h₁) (H h₂)
  have hk₂ : P.k₂ = Q.k₂ := by linarith
  have hcoe : coefficients P = coefficients Q := by simp [coefficients, hk, hk₂, ha]
  rw [← fromCoefficients_coefficients P hfirst,
    ← fromCoefficients_coefficients Q (hk ▸ hfirst), hcoe]

/-- Three distinct positive sampling times give an injective prediction map on the
stated domain, including equal rates and zero processivity. This is the published
global identifiability claim (not checked against the source here).

Source: Marsh, Dufresne, Byrne and Harrington, [PMC9588486, Proposition 20 and Theorem 1](https://pmc.ncbi.nlm.nih.gov/articles/PMC9588486/).

The first two times already suffice with the shared known zero initial condition. -/
theorem prediction_injective_three (times : Fin 3 → ℝ) (hp : ∀ i, 0 < times i)
    (ht : Function.Injective times) :
    Set.InjOn (prediction times) {P | Admissible P} := by
  intro P hP Q _ h
  have hP' : Admissible P := hP
  exact eq_of_two_observations (hp 0).ne' (hp 1).ne'
    (fun e => (by decide : (0 : Fin 3) ≠ 1) (ht e))
    (mul_ne_zero (sub_pos.mpr hP'.2.2.2).ne' hP'.1.ne') (congrFun h 0) (congrFun h 1)

/-- If processivity is one, the influx is zero and `s₁` vanishes (not stated here).
Varying the second rate leaves every observation unchanged.

Source: Marsh, Dufresne, Byrne and Harrington, [PMC9588486, Eq. (10) and §4.4](https://pmc.ncbi.nlm.nih.gov/articles/PMC9588486/).

This boundary obstruction is derived by substituting zero influx. -/
theorem observe_processivity_one (a b c t : ℝ) :
    observe ⟨a, b, 1⟩ t = observe ⟨a, c, 1⟩ t := by
  simp [observe, s₂, s₁, s₀, influx]

/-- With first rate zero and the stated initial condition, the observation is
constant and neither of the remaining parameters can be inferred. In contrast,
second rate zero alone is not an obstruction to the two-time algebra.

Source: Marsh, Dufresne, Byrne and Harrington, [PMC9588486, Eq. (10) and §4.4](https://pmc.ncbi.nlm.nih.gov/articles/PMC9588486/).

This boundary obstruction is derived by evaluating the explicit solution. -/
theorem observe_first_rate_zero (b q t : ℝ) : observe ⟨0, b, q⟩ t = (5, 0, 0) := by
  simp [observe, s₂, s₁, s₀, influx]

end Domains.Biology.SystemsBiology.LinearERK
