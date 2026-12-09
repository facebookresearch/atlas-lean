/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.Astrophysics.SchwarzschildCriterion
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Tests of the Schwarzschild criterion

Exponential profiles instantiate the criterion with gravity `3`, pressure scale height `2`,
and molecular weight and mass `1` with Boltzmann constant `6`, giving equilibrium density `1/6`.
Surrounding gradients below, equal to, and above `2/5` exercise stable,
neutral, and unstable displacements. The stable corollary retains arbitrary initial velocity
and release from rest; radiative fluxes and the monatomic entropy expression are also checked.

Sources: O. R. Pols, *Stellar Structure and Evolution*, Utrecht University lecture notes
(September 2011), Sections 5.5.1–5.5.2, Eqs. (5.40)–(5.50), Fig. 5.3, Eq. (5.54) and the
buoyancy acceleration following it;
https://www.astro.ru.nl/~onnop/education/stev_utrecht_notes/chapter5-6.pdf.
Queen's University Belfast, PHY412 *Stellar Structure and Evolution*, Lecture 4, convection;
https://star.pst.qub.ac.uk/~sjs/teaching/stellarevol/index.html.
-/

open Filter Topology

namespace MathlibExtTest.Physics.SchwarzschildCriterion

private noncomputable def pressure (r : ℝ) : ℝ := Real.exp (-r / 2)

private noncomputable def temperature (α r : ℝ) : ℝ := Real.exp (-α * r / 2)

private noncomputable def density (α r : ℝ) : ℝ := pressure r / (6 * temperature α r)

private theorem profile (α : ℝ) (β : ℝ := 2 / 5) :
    let ε := fun r => (density β r - density α r) / density α r
    let b := fun r => 3 * (density α r / density β r - 1)
    ε 0 = 0 ∧ deriv ε 0 = (β - α) / 2 ∧ deriv b 0 = -3 * ((β - α) / 2) ∧
    ((∀ d : ℝ, d ≠ 0 → d * ((-3 * ((β - α) / 2)) * d) < 0) ↔ α < β) ∧
    (α < β → ∃ N : ℝ, 0 < N ∧ N ^ 2 = (3 / 2) * (β - α) ∧
      ∀ x : ℝ → ℝ, ContDiff ℝ 2 x →
        (∀ t, deriv (deriv x) t = (-3 * ((β - α) / 2)) * x t) →
        (∀ t, x t = x 0 * Real.cos (N * t) + deriv x 0 / N * Real.sin (N * t)) ∧
        (deriv x 0 = 0 → ∀ t, x t = x 0 * Real.cos (N * t))) ∧
    (∀ K : ℝ, 0 < K → α = K * α / K ∧
      ((∀ d : ℝ, 0 < d → 0 < (-3 * ((β - α) / 2)) * d) ↔ β < K * α / K)) ∧
    ((∀ᶠ r in 𝓝 (0 : ℝ),
      0 = (5 / 2 : ℝ) * Real.log (temperature β r) - Real.log (pressure r)) →
      β = 2 / 5) := by
  have hP : HasDerivAt pressure (-1 / 2) 0 := by
    change HasDerivAt (fun r : ℝ => Real.exp (-r / 2)) (-1 / 2) 0
    simpa using ((hasDerivAt_id' (0 : ℝ)).neg.div_const 2).exp
  have hlogP : HasDerivAt (fun r => Real.log (pressure r)) (-1 / 2) 0 := by
    convert (hasDerivAt_id' (0 : ℝ)).neg.div_const 2 using 1
    ext r
    simp [pressure]
  have hlogT (γ : ℝ) : HasDerivAt (fun r => Real.log (temperature γ r)) (-γ / 2) 0 := by
    simpa [temperature] using ((hasDerivAt_id' (0 : ℝ)).const_mul (-γ)).div_const 2
  have hcont (γ : ℝ) : ContinuousAt (temperature γ) 0 := by
    exact ((((hasDerivAt_id' (0 : ℝ)).const_mul (-γ)).div_const 2).exp).continuousAt
  have h := MathlibExt.Physics.schwarzschild_criterion pressure (temperature α)
    (temperature β) (density α) (density β) (fun _ => 0)
    0 3 2 1 1 6 α β
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp [pressure]) (by simp [temperature]) (by simp [temperature])
    (hcont α) (hcont β)
    (by intro r; simp [density]) (by intro r; simp [density])
    (by convert hP using 1; norm_num [density, pressure, temperature])
    (by simpa using hlogP) (by simpa using hlogT α) (by simpa using hlogT β)
    (Eventually.of_forall fun _ => rfl)
  dsimp only at h ⊢
  have hb : deriv (fun r => 3 * (density α r / density β r - 1)) 0 =
      -3 * ((β - α) / 2) := h.2.2.1.deriv
  have ha (d : ℝ) : deriv (fun r => 3 * (density α r / density β r - 1)) 0 * d =
      (-3 * ((β - α) / 2)) * d := by rw [hb]
  refine ⟨h.1, h.2.1.deriv, hb, ?_, ?_, ?_, ?_⟩
  · simpa only [ha] using h.2.2.2.2.1
  · intro hstable
    obtain ⟨N, hN, hNsq, hsol⟩ := h.2.2.2.2.2.1 hstable
    refine ⟨N, hN, hNsq, ?_⟩
    intro x hx hode
    exact hsol x hx (by simpa only [ha] using hode)
  · intro K hK
    simpa only [ha] using h.2.2.2.2.2.2.1 K (K * α) (K * α) hK rfl rfl
  · intro hs
    apply h.2.2.2.2.2.2.2
    refine ⟨0, ?_⟩
    exact hs.mono fun r hr => by rw [← hr]; norm_num

private theorem oscillator_fixture (v : ℝ) :
    ∃ x : ℝ → ℝ, ContDiff ℝ 2 x ∧ x 0 = 3 ∧ deriv x 0 = v ∧
      (∀ t, deriv (deriv x) t = -4 * x t) ∧
      ∃ N : ℝ, 0 < N ∧ N ^ 2 = 4 ∧
        (∀ t, x t = 3 * Real.cos (N * t) + v / N * Real.sin (N * t)) ∧
        (v = 0 → ∀ t, x t = 3 * Real.cos (N * t)) := by
  let x : ℝ → ℝ := fun t => 3 * Real.cos (2 * t) + v / 2 * Real.sin (2 * t)
  have hx : ContDiff ℝ 2 x :=
    (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).add
      (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))
  have hc (t : ℝ) : HasDerivAt (fun t : ℝ => Real.cos (2 * t))
      (-Real.sin (2 * t) * 2) t := by
    simpa using ((hasDerivAt_id t).const_mul 2).cos
  have hs (t : ℝ) : HasDerivAt (fun t : ℝ => Real.sin (2 * t))
      (Real.cos (2 * t) * 2) t := by
    simpa using ((hasDerivAt_id t).const_mul 2).sin
  have hd (t : ℝ) : HasDerivAt x (-6 * Real.sin (2 * t) + v * Real.cos (2 * t)) t := by
    convert ((hc t).const_mul 3).add ((hs t).const_mul (v / 2)) using 1
    ring
  have hvel : deriv x = fun t => -6 * Real.sin (2 * t) + v * Real.cos (2 * t) := by
    funext t
    exact (hd t).deriv
  have hvd (t : ℝ) :
      HasDerivAt (fun t => -6 * Real.sin (2 * t) + v * Real.cos (2 * t)) (-4 * x t) t := by
    convert ((hs t).const_mul (-6)).add ((hc t).const_mul v) using 1
    dsimp [x]
    ring
  have hode (t : ℝ) : deriv (deriv x) t = -4 * x t := by
    rw [hvel]
    exact (hvd t).deriv
  have hx0 : x 0 = 3 := by simp [x]
  have hv0 : deriv x 0 = v := by simpa using (hd 0).deriv
  obtain ⟨N, hN, hNsq, hsol⟩ := (profile (-34 / 15)).2.2.2.2.1 (by norm_num)
  have hsolution := hsol x hx (by intro t; rw [hode]; norm_num)
  refine ⟨x, hx, hx0, hv0, hode, N, hN, ?_, ?_, ?_⟩
  · convert hNsq using 1
    norm_num
  · intro t
    simpa only [hx0, hv0] using hsolution.1 t
  · intro hv t
    simpa only [hx0] using hsolution.2 (hv0.trans hv) t

example : density (1 / 5) 0 = 1 / 6 ∧
    deriv (fun r => (density (2 / 5) r - density (1 / 5) r) / density (1 / 5) r) 0 = 1 / 10 ∧
    deriv (fun r => 3 * (density (1 / 5) r / density (2 / 5) r - 1)) 0 = -3 / 10 := by
  refine ⟨by norm_num [density, pressure, temperature], ?_, ?_⟩
  · rw [(profile (1 / 5)).2.1]
    norm_num
  · rw [(profile (1 / 5)).2.2.1]
    norm_num

example :
    deriv (fun r => (density (2 / 5) r - density (2 / 5) r) / density (2 / 5) r) 0 = 0 ∧
    deriv (fun r => 3 * (density (2 / 5) r / density (2 / 5) r - 1)) 0 = 0 := by
  constructor
  · rw [(profile (2 / 5)).2.1]
    norm_num
  · rw [(profile (2 / 5)).2.2.1]
    norm_num

example :
    deriv (fun r => (density (2 / 5) r - density (3 / 5) r) / density (3 / 5) r) 0 = -1 / 10 ∧
    deriv (fun r => 3 * (density (3 / 5) r / density (2 / 5) r - 1)) 0 = 3 / 10 := by
  constructor
  · rw [(profile (3 / 5)).2.1]
    norm_num
  · rw [(profile (3 / 5)).2.2.1]
    norm_num

example :
    ((-3 * ((2 / 5 - 1 / 5) / 2) : ℝ) * 3 < 0) ∧
    ((-3 * ((2 / 5 - 1 / 5) / 2) : ℝ) * (-3) > 0) ∧
    (∀ d : ℝ, d ≠ 0 → d * ((-3 * ((2 / 5 - 1 / 5) / 2)) * d) < 0) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  exact (profile (1 / 5)).2.2.2.1.mpr (by norm_num)

example :
    (¬ ∀ d : ℝ, d ≠ 0 → d * ((-3 * ((2 / 5 - 2 / 5) / 2)) * d) < 0) ∧
    ((-3 * ((2 / 5 - 2 / 5) / 2) : ℝ) * 3 = 0) ∧
    ((-3 * ((2 / 5 - 2 / 5) / 2) : ℝ) * (-3) = 0) := by
  refine ⟨?_, by norm_num, by norm_num⟩
  rw [(profile (2 / 5)).2.2.2.1]
  norm_num

example :
    ((-3 * ((2 / 5 - 3 / 5) / 2) : ℝ) * 3 > 0) ∧
    ((-3 * ((2 / 5 - 3 / 5) / 2) : ℝ) * (-3) < 0) ∧
    (¬ ∀ d : ℝ, d ≠ 0 → d * ((-3 * ((2 / 5 - 3 / 5) / 2)) * d) < 0) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [(profile (3 / 5)).2.2.2.1]
  norm_num

example : ∃ N : ℝ, 0 < N ∧ N ^ 2 = 3 / 10 ∧
    ∀ x : ℝ → ℝ, ContDiff ℝ 2 x →
      (∀ t, deriv (deriv x) t = -(3 / 10) * x t) → x 0 = 3 → deriv x 0 = 2 →
      ∀ t, x t = 3 * Real.cos (N * t) + 2 / N * Real.sin (N * t) := by
  obtain ⟨N, hN, hNsq, hsol⟩ := (profile (1 / 5)).2.2.2.2.1 (by norm_num)
  refine ⟨N, hN, ?_, ?_⟩
  · convert hNsq using 1
    norm_num
  · intro x hx hode hx0 hv0 t
    have h := (hsol x hx (by convert hode using 1; norm_num)).1 t
    simpa only [hx0, hv0] using h

example : ∃ N : ℝ, 0 < N ∧
    ∀ x : ℝ → ℝ, ContDiff ℝ 2 x →
      (∀ t, deriv (deriv x) t = -(3 / 10) * x t) → x 0 = 3 → deriv x 0 = 0 →
      ∀ t, x t = 3 * Real.cos (N * t) := by
  obtain ⟨N, hN, _, hsol⟩ := (profile (1 / 5)).2.2.2.2.1 (by norm_num)
  refine ⟨N, hN, ?_⟩
  intro x hx hode hx0 hv0 t
  have h := (hsol x hx (by convert hode using 1; norm_num)).2 hv0 t
  simpa only [hx0] using h

example : (3 / 5 : ℝ) = 3 / 2 / (5 / 2) ∧
    (∀ d : ℝ, 0 < d → 0 < (-3 * ((2 / 5 - 3 / 5) / 2)) * d) := by
  obtain ⟨_, hout⟩ := (profile (3 / 5)).2.2.2.2.2.1 (5 / 2) (by norm_num)
  constructor
  · norm_num
  · apply hout.mpr
    norm_num

example : ∃ x : ℝ → ℝ, ContDiff ℝ 2 x ∧ x 0 = 3 ∧ deriv x 0 = 2 ∧
    (∀ t, deriv (deriv x) t = -4 * x t) ∧
    ∃ N : ℝ, 0 < N ∧ N ^ 2 = 4 ∧
      ∀ t, x t = 3 * Real.cos (N * t) + 2 / N * Real.sin (N * t) := by
  obtain ⟨x, hx, hx0, hv0, hode, N, hN, hNsq, hsol, _⟩ := oscillator_fixture 2
  exact ⟨x, hx, hx0, hv0, hode, N, hN, hNsq, hsol⟩

example : ∃ x : ℝ → ℝ, ContDiff ℝ 2 x ∧ x 0 = 3 ∧ deriv x 0 = 0 ∧
    (∀ t, deriv (deriv x) t = -4 * x t) ∧
    ∃ N : ℝ, 0 < N ∧ N ^ 2 = 4 ∧ ∀ t, x t = 3 * Real.cos (N * t) := by
  obtain ⟨x, hx, hx0, hv0, hode, N, hN, hNsq, _, hrest⟩ := oscillator_fixture 0
  exact ⟨x, hx, hx0, hv0, hode, N, hN, hNsq, hrest rfl⟩

example :
    (∀ᶠ r in 𝓝 (0 : ℝ),
      0 = (5 / 2 : ℝ) * Real.log (temperature (2 / 5) r) - Real.log (pressure r)) ∧
    (∀ β : ℝ, (∀ᶠ r in 𝓝 (0 : ℝ),
      0 = (5 / 2 : ℝ) * Real.log (temperature β r) - Real.log (pressure r)) → β = 2 / 5) := by
  constructor
  · apply Eventually.of_forall
    intro r
    simp only [temperature, pressure, Real.log_exp]
    ring
  · intro β hs
    exact (profile (1 / 5) β).2.2.2.2.2.2 hs

example : (1 / 5 : ℝ) = 1 / 2 / (5 / 2) ∧
    (¬ ∀ d : ℝ, 0 < d → 0 < (-3 * ((2 / 5 - 1 / 5) / 2)) * d) := by
  obtain ⟨_, hout⟩ := (profile (1 / 5)).2.2.2.2.2.1 (5 / 2) (by norm_num)
  constructor
  · norm_num
  · rw [hout]
    norm_num

example : (2 / 5 : ℝ) = 1 / (5 / 2) ∧
    (¬ ∀ d : ℝ, 0 < d → 0 < (-3 * ((2 / 5 - 2 / 5) / 2)) * d) := by
  obtain ⟨_, hout⟩ := (profile (2 / 5)).2.2.2.2.2.1 (5 / 2) (by norm_num)
  constructor
  · norm_num
  · rw [hout]
    norm_num

example : ¬ ∀ᶠ r in 𝓝 (0 : ℝ),
    0 = (5 / 2 : ℝ) * Real.log (temperature (3 / 5) r) - Real.log (pressure r) := by
  intro hs
  have hβ := (profile (1 / 5) (3 / 5)).2.2.2.2.2.2 hs
  norm_num at hβ

end MathlibExtTest.Physics.SchwarzschildCriterion
