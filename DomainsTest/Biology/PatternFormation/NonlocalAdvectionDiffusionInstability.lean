/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PatternFormation.NonlocalAdvectionDiffusionInstability

/-!
# Tests for nonlocal advection–diffusion instability

These corollaries specialize the theorem to two spatial dimensions and two species.
They cover mixed-sign frequencies, unequal diffusion, classical linearization, sign
representatives, symmetric and asymmetric spectra, and both directions of the growth criterion.

## Private declarations

* `DomainsTest.Biology.PatternFormation.NonlocalAdvectionDiffusionInstability.KernelAssumptions`.
* `DomainsTest.Biology.PatternFormation.NonlocalAdvectionDiffusionInstability.mixed_sign_modes`.
* `DomainsTest.Biology.PatternFormation.NonlocalAdvectionDiffusionInstability.mass_and_linearization`.
* `DomainsTest.Biology.PatternFormation.NonlocalAdvectionDiffusionInstability.symmetric_sign_representatives`.
* `DomainsTest.Biology.PatternFormation.NonlocalAdvectionDiffusionInstability.asymmetric_two_roots`.
* `DomainsTest.Biology.PatternFormation.NonlocalAdvectionDiffusionInstability.growth_criterion`.
* `DomainsTest.Biology.PatternFormation.NonlocalAdvectionDiffusionInstability.growing_mixed_mode`.
* `DomainsTest.Biology.PatternFormation.NonlocalAdvectionDiffusionInstability.no_growing_mode`.
-/

open MeasureTheory Matrix
open WantedExt.Biology.NonlocalAdvectionDiffusionInstabilityWanted

namespace DomainsTest.Biology.PatternFormation.NonlocalAdvectionDiffusionInstability

private def KernelAssumptions (L : Fin 2 → ℝ) (K : Space 2 → ℝ) : Prop :=
  IsPeriodic L K ∧ (∀ x, K (-x) = K x) ∧ (∀ x, 0 ≤ K x) ∧
    IntegrableOn K (periodBox L) ∧ (∫ x in periodBox L, K x) = 1

private theorem mixed_sign_modes (K : Space 2 → ℝ)
    (hK : KernelAssumptions ![2, 3] K) :
    let L : Fin 2 → ℝ := ![2, 3]
    let D : Fin 2 → ℝ := ![1, 2]
    let p : Fin 2 → ℝ := ![3, 4]
    let γ : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 2], ![-3, 4]]
    let q : Fin 2 → ℤ := ![1, -1]
    let ρ := homogeneousDensity L p
    IsPeriodic L (character (waveVector L q)) ∧
    0 < ∑ h, (waveVector L q h) ^ 2 ∧
    (∀ (σ : ℂ) (w : Fin 2 → ℂ) t i,
      (∫ x in periodBox L, fourierMode L q σ w t x i) = 0) ∧
    (∀ (σ : ℂ) (w : Fin 2 → ℂ),
      IsLinearizedSolution L K D ρ γ (fourierMode L q σ w) ↔
        σ • w = ((∑ h, (waveVector L q h) ^ 2 : ℝ) : ℂ) •
          ((modalMatrix L K D ρ γ q).map Complex.ofReal *ᵥ w)) ∧
    (∀ (σ : ℂ) (w : Fin 2 → ℂ) t x i,
      (fourierMode L (-q) (star σ) (fun j => star (w j)) t x i).re =
        (fourierMode L q σ w t x i).re) := by
  dsimp only
  have hL : ∀ h : Fin 2, 0 < (![2, 3] : Fin 2 → ℝ) h := by
    intro h; fin_cases h <;> norm_num
  have hD : ∀ i : Fin 2, 0 < (![1, 2] : Fin 2 → ℝ) i := by
    intro i; fin_cases i <;> norm_num
  have hp : ∀ i : Fin 2, 0 < (![3, 4] : Fin 2 → ℝ) i := by
    intro i; fin_cases i <;> norm_num
  have ht := linear_instability_iff (by norm_num : 0 < 2) (by norm_num : 0 < 2)
    ![2, 3] hL ![1, 2] ![3, 4] hD hp ![![1, 2], ![-3, 4]] K
    hK.1 hK.2.1 hK.2.2.1 hK.2.2.2.1 hK.2.2.2.2
  have hq : (![1, -1] : Fin 2 → ℤ) ≠ 0 := by
    intro h; have := congrFun h 0; norm_num at this
  obtain ⟨_, _, hs, hm, hd, hc⟩ := ht.2.2.2.2.1 ![1, -1]
  exact ⟨(ht.2.2.2.1 _).2 ⟨![1, -1], rfl⟩, hs hq, hm hq, hd, hc⟩

private theorem mass_and_linearization (K : Space 2 → ℝ)
    (hK : KernelAssumptions ![2, 3] K)
    (v : Space 2 → Fin 2 → ℂ) (hv : IsPeriodic ![2, 3] v)
    (hc : ∀ i, ContDiff ℝ 2 (fun x => v x i)) :
    let L : Fin 2 → ℝ := ![2, 3]
    let D : Fin 2 → ℝ := ![1, 2]
    let p : Fin 2 → ℝ := ![3, 4]
    let γ : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 2], ![-3, 4]]
    let ρ := homogeneousDensity L p
    (∀ i, 0 < ρ i ∧ (∫ _x in periodBox L, ρ i) = p i) ∧
    (∀ x i, nonlinearRHS L K D γ (fun _ j => (ρ j : ℂ)) x i = 0) ∧
    (∀ x i, HasDerivAt (fun ε : ℝ => nonlinearRHS L K D γ
      (fun y j => (ρ j : ℂ) + (ε : ℂ) * v y j) x i)
      (linearizedRHS L K D ρ γ v x i) 0) := by
  have hL : ∀ h : Fin 2, 0 < (![2, 3] : Fin 2 → ℝ) h := by
    intro h; fin_cases h <;> norm_num
  have hD : ∀ i : Fin 2, 0 < (![1, 2] : Fin 2 → ℝ) i := by
    intro i; fin_cases i <;> norm_num
  have hp : ∀ i : Fin 2, 0 < (![3, 4] : Fin 2 → ℝ) i := by
    intro i; fin_cases i <;> norm_num
  have ht := linear_instability_iff (by norm_num : 0 < 2) (by norm_num : 0 < 2)
    ![2, 3] hL ![1, 2] ![3, 4] hD hp ![![1, 2], ![-3, 4]] K
    hK.1 hK.2.1 hK.2.2.1 hK.2.2.2.1 hK.2.2.2.2
  exact ⟨ht.1, ht.2.1, ht.2.2.1 v hv hc⟩

private theorem symmetric_sign_representatives (K : Space 2 → ℝ)
    (hK : KernelAssumptions (fun _ => 1) K) :
    let L : Fin 2 → ℝ := fun _ => 1
    let D : Fin 2 → ℝ := ![1, 2]
    let ρ : Fin 2 → ℝ := fun _ => 1
    let γ : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 2], ![2, 4]]
    let R : Set (Fin 2 → ℤ) := {q | 0 < q 0 ∨ (q 0 = 0 ∧ 0 < q 1)}
    (modalMatrix L K D ρ γ ![1, -1]).IsSymm ∧
    (∀ μ : ℂ, Module.End.HasEigenvalue
      (Matrix.toLin' ((modalMatrix L K D ρ γ ![1, -1]).map Complex.ofReal)) μ →
        μ.im = 0) ∧
    (∀ a : Fin 2, (twoSpeciesRoots D ρ γ
      (kernelFourierCoeff L K ![1, -1]).re a).im = 0) ∧
    (IsLinearlyUnstable L K D ρ γ ↔ ∃ (q : Fin 2 → ℤ) (μ : ℂ),
      q ≠ 0 ∧ q ∈ R ∧ 0 < μ.re ∧ Module.End.HasEigenvalue
        (Matrix.toLin' ((modalMatrix L K D ρ γ q).map Complex.ofReal)) μ) := by
  have hD : ∀ i : Fin 2, 0 < (![1, 2] : Fin 2 → ℝ) i := by
    intro i; fin_cases i <;> norm_num
  have ht := linear_instability_iff (by norm_num : 0 < 2) (by norm_num : 0 < 2)
    (fun _ => 1) (by norm_num) ![1, 2] (fun _ => 1) hD (by norm_num)
    ![![1, 2], ![2, 4]] K hK.1 hK.2.1 hK.2.2.1 hK.2.2.2.1 hK.2.2.2.2
  have hρ : homogeneousDensity (fun _ : Fin 2 => 1) (fun _ : Fin 2 => 1) =
      fun _ => 1 := by
    ext i; simp [homogeneousDensity, torusVolume]
  rw [hρ] at ht
  have hs : Matrix.IsSymm (![![1, 2], ![2, 4]] : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    change (![![1, 2], ![2, 4]] : Fin 2 → Fin 2 → ℝ) j i =
      (![![1, 2], ![2, 4]] : Fin 2 → Fin 2 → ℝ) i j
    fin_cases i <;> fin_cases j <;> norm_num
  have hr : ∀ q : Fin 2 → ℤ, q ≠ 0 →
      ((0 < q 0 ∨ (q 0 = 0 ∧ 0 < q 1)) ↔
        ¬ (0 < (-q) 0 ∨ ((-q) 0 = 0 ∧ 0 < (-q) 1))) := by
    intro q hq
    have hn : q 0 ≠ 0 ∨ q 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hq
      ext i; fin_cases i <;> simp [h.1, h.2]
    simp only [Pi.neg_apply]
    omega
  exact ⟨(ht.2.2.2.2.2.2.2.1 hs (by simp) ![1, -1]).1,
    (ht.2.2.2.2.2.2.2.1 hs (by simp) ![1, -1]).2,
    (ht.2.2.2.2.2.2.2.2 (Equiv.refl (Fin 2))).2.1 (by norm_num) ![1, -1],
    ht.2.2.2.2.2.2.1 _ hr⟩

private theorem asymmetric_two_roots (K : Space 2 → ℝ)
    (hK : KernelAssumptions (fun _ => 1) K) (q : Fin 2 → ℤ)
    (hk : (kernelFourierCoeff (fun _ => 1) K q).re = 1 / 2) :
    let γ : Matrix (Fin 2) (Fin 2) ℝ := ![![0, 1], ![-1, 0]]
    let A := Matrix.toLin' ((modalMatrix (fun _ => 1) K
      (fun _ : Fin 2 => 1) (fun _ => 1) γ q).map Complex.ofReal)
    Module.End.HasEigenvalue A (-1 + Complex.I / 2) ∧
    Module.End.HasEigenvalue A (-1 - Complex.I / 2) ∧
    (-1 + Complex.I / 2 : ℂ).im ≠ 0 ∧ (-1 - Complex.I / 2 : ℂ).im ≠ 0 := by
  have ht := linear_instability_iff (by norm_num : 0 < 2) (by norm_num : 0 < 2)
    (fun _ => 1) (by norm_num) (fun _ => 1) (fun _ => 1) (by norm_num)
    (by norm_num) ![![0, 1], ![-1, 0]] K
    hK.1 hK.2.1 hK.2.2.1 hK.2.2.2.1 hK.2.2.2.2
  have hρ : homogeneousDensity (fun _ : Fin 2 => 1) (fun _ : Fin 2 => 1) =
      fun _ => 1 := by
    ext i; simp [homogeneousDensity, torusVolume]
  rw [hρ] at ht
  have he := (ht.2.2.2.2.2.2.2.2 (Equiv.refl (Fin 2))).1 q
  simp only [Function.comp_def, Equiv.refl_apply, hk] at he
  have hroot (a : Fin 2) :
      twoSpeciesRoots (fun _ => 1) (fun _ => 1) ![![0, 1], ![-1, 0]] (1 / 2) a =
        if a = 0 then -1 + Complex.I / 2 else -1 - Complex.I / 2 := by
    fin_cases a <;> norm_num [twoSpeciesRoots, twoSpeciesDiscriminant,
      Complex.sqrt_neg_one]
    ring
  refine ⟨(he _).2 (Or.inl (hroot 0).symm),
    (he _).2 (Or.inr (hroot 1).symm), ?_, ?_⟩ <;> norm_num

private theorem growth_criterion (K : Space 2 → ℝ)
    (hK : KernelAssumptions (fun _ => 1) K) :
    IsLinearlyUnstable (fun _ => 1) K (fun _ : Fin 2 => 1) (fun _ => 1)
      ![![-3, 2], ![2, -3]] ↔ ∃ q : Fin 2 → ℤ, q ≠ 0 ∧
        3 * (kernelFourierCoeff (fun _ => 1) K q).re +
          |2 * (kernelFourierCoeff (fun _ => 1) K q).re| > 1 := by
  have ht := linear_instability_iff (by norm_num : 0 < 2) (by norm_num : 0 < 2)
    (fun _ => 1) (by norm_num) (fun _ => 1) (fun _ => 1) (by norm_num)
    (by norm_num) ![![-3, 2], ![2, -3]] K
    hK.1 hK.2.1 hK.2.2.1 hK.2.2.2.1 hK.2.2.2.2
  have he := (ht.2.2.2.2.2.2.2.2 (Equiv.refl (Fin 2))).2.2
    (by simp) (by simp) (by simp) (by norm_num) (by norm_num)
  have hρ : homogeneousDensity (fun _ : Fin 2 => 1) (fun _ : Fin 2 => 1) =
      fun _ => 1 := by
    ext i; simp [homogeneousDensity, torusVolume]
  rw [hρ] at he
  simpa using he

private theorem growing_mixed_mode (K : Space 2 → ℝ)
    (hK : KernelAssumptions (fun _ => 1) K)
    (hk : (kernelFourierCoeff (fun _ => 1) K ![1, -1]).re = 1 / 2) :
    IsLinearlyUnstable (fun _ => 1) K (fun _ : Fin 2 => 1) (fun _ => 1)
      ![![-3, 2], ![2, -3]] := by
  apply (growth_criterion K hK).2
  refine ⟨![1, -1], ?_, ?_⟩
  · intro h; have := congrFun h 0; norm_num at this
  · rw [hk]; norm_num

private theorem no_growing_mode (K : Space 2 → ℝ)
    (hK : KernelAssumptions (fun _ => 1) K)
    (hk : ∀ q : Fin 2 → ℤ, q ≠ 0 →
      3 * (kernelFourierCoeff (fun _ => 1) K q).re +
        |2 * (kernelFourierCoeff (fun _ => 1) K q).re| ≤ 1) :
    ¬ IsLinearlyUnstable (fun _ => 1) K (fun _ : Fin 2 => 1) (fun _ => 1)
      ![![-3, 2], ![2, -3]] := by
  intro hi
  obtain ⟨q, hq, hg⟩ := (growth_criterion K hK).1 hi
  exact (not_lt_of_ge (hk q hq)) hg

end DomainsTest.Biology.PatternFormation.NonlocalAdvectionDiffusionInstability
