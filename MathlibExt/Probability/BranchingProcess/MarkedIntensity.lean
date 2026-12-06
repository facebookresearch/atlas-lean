/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.MarkedGenerator
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith

/-!
# The intensity of a generation

Mixing finite counting measures over a probability space gives a **measure**, not the law of
a randomly chosen particle or the distribution of the population size. Its mass is bounded
by the mean number of particles. Bounded signed tests of this measure have the same values
as the expected sums over the random configuration. There is no normalization by its size;
in particular the empty configuration contributes zero.
-/

@[expose] public section

open MeasureTheory Multiset
open scoped ENNReal

namespace MathlibExt.Probability.MarkedBranching

variable {E Ω : Type*} [MeasurableSpace Ω]

/-- The first-moment functional of a random finite configuration `X` under `P`:
`moment P X f = ∫ (∑_{p ∈ X ω} f p) dP(ω)`, a Bochner integral, which is `0` when the
integrand is not integrable. -/
noncomputable def moment (P : Measure Ω) (X : Ω → Config E) (f : ℕ × E → ℝ) : ℝ :=
  ∫ ω, sumAtoms f (X ω) ∂P

/-- If the population size `ω ↦ |X ω|` is integrable for `P`, `|f p| ≤ C` for every `p`, and
`ω ↦ ∑_{p ∈ X ω} f p` is a.e.-strongly measurable for `P`, then that lifted observable is
integrable for `P`. -/
theorem integrable_sumAtoms {P : Measure Ω} {X : Ω → Config E} {f : ℕ × E → ℝ} {C : ℝ}
    (hN : Integrable (fun ω => ((X ω).card : ℝ)) P) (hf : ∀ p, |f p| ≤ C)
    (hm : AEStronglyMeasurable (fun ω => sumAtoms f (X ω)) P) :
    Integrable (fun ω => sumAtoms f (X ω)) P := by
  apply (hN.const_mul C).mono' hm
  exact ae_of_all _ fun ω => by simpa [Real.norm_eq_abs, mul_comm] using abs_sumAtoms_le hf (X ω)

/-- For a configuration of one generation-zero particle with mark `Y`, the first moment of
`atGen m θ` is `∫ θ (Y ω) dP(ω)` if `m = 0`, and `0` otherwise, for any measure `P`. -/
theorem moment_singleton (P : Measure Ω) (Y : Ω → E) (m : ℕ) (θ : E → ℝ) :
    moment P (fun ω => (0, Y ω) ::ₘ (0 : Config E)) (atGen m θ) =
      if m = 0 then ∫ ω, θ (Y ω) ∂P else 0 := by
  cases m <;> simp [moment, atGen]

variable [MeasurableSpace E]

/-- The unnormalized empirical measure of generation `m`: `∑_{(m, x) ∈ η} δ_x`, counting
multiplicity. -/
noncomputable def empirical (m : ℕ) (η : Config E) : Measure E :=
  sumAtoms (atGen m (fun x => Measure.dirac x)) η

/-- The intensity of generation `m`: the mean `P.bind (ω ↦ empirical m (X ω))` of the random
empirical measure. The Giry bind gives `0` when `ω ↦ empirical m (X ω)` is not a.e.-measurable
for `P`. -/
noncomputable def intensity (P : Measure Ω) (X : Ω → Config E) (m : ℕ) : Measure E :=
  P.bind (fun ω => empirical m (X ω))

private theorem lintegral_empirical (m : ℕ) (η : Config E) {g : E → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x ∂(empirical m η) = sumAtoms (atGen m g) η := by
  induction η using Multiset.induction_on with
  | empty => simp [empirical]
  | cons p η ih =>
    change ∫⁻ x, g x ∂(sumAtoms _ (p ::ₘ η)) = _
    rw [sumAtoms_cons, lintegral_add_measure, sumAtoms_cons]
    change (∫⁻ x, g x ∂(atGen m (fun y => Measure.dirac y) p)) +
      (∫⁻ x, g x ∂(empirical m η)) = _
    rw [ih]
    by_cases h : p.1 = m <;> simp [atGen, h, lintegral_dirac' _ hg]

/-- If `ω ↦ empirical m (X ω)` is a.e. measurable and `g ≥ 0` is measurable, then
`∫⁻ g d(intensity P X m) = ∫⁻ (∑_{(m, x) ∈ X ω} g x) dP(ω)`. -/
theorem lintegral_intensity (P : Measure Ω) (X : Ω → Config E) (m : ℕ)
    (hX : AEMeasurable (fun ω => empirical m (X ω)) P) {g : E → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x ∂(intensity P X m) = ∫⁻ ω, sumAtoms (atGen m g) (X ω) ∂P := by
  rw [intensity, Measure.lintegral_bind hX hg.aemeasurable]
  simp_rw [lintegral_empirical m _ hg]

/-- If `ω ↦ empirical m (X ω)` is a.e.-measurable for `P` and `∫⁻ |X ω| dP(ω) < ∞`, then
`intensity P X m` is a finite measure; there is no requirement of unit mass. -/
theorem isFiniteMeasure_intensity (P : Measure Ω) (X : Ω → Config E) (m : ℕ)
    (hX : AEMeasurable (fun ω => empirical m (X ω)) P)
    (hN : (∫⁻ ω, ((X ω).card : ℝ≥0∞) ∂P) < ∞) : IsFiniteMeasure (intensity P X m) := by
  have hcount (η : Config E) : sumAtoms (atGen m (fun _ => (1 : ℝ≥0∞))) η ≤ (η.card : ℝ≥0∞) := by
    induction η using Multiset.induction_on with
    | empty => simp
    | cons p η ih =>
      have hp : atGen m (fun _ : E => (1 : ℝ≥0∞)) p ≤ 1 := by
        by_cases h : p.1 = m <;> simp [atGen, h]
      simpa [add_comm] using add_le_add hp ih
  constructor
  calc intensity P X m Set.univ = ∫⁻ _, (1 : ℝ≥0∞) ∂(intensity P X m) := by simp
    _ = _ := lintegral_intensity P X m hX measurable_const
    _ ≤ _ := lintegral_mono fun ω => hcount (X ω)
    _ < ∞ := hN

omit [MeasurableSpace E] in
private lemma nonneg_atoms (m : ℕ) {θ : E → ℝ} (hθ : ∀ x, 0 ≤ θ x) (η : Config E) :
    0 ≤ sumAtoms (atGen m θ) η := by
  induction η using Multiset.induction_on with
  | empty => simp
  | cons p η ih =>
    rw [sumAtoms_cons]
    exact add_nonneg (by by_cases h : p.1 = m <;> simp [atGen, h, hθ]) ih

omit [MeasurableSpace E] in
private lemma ofReal_atoms (m : ℕ) {θ : E → ℝ} (hθ : ∀ x, 0 ≤ θ x) (η : Config E) :
    ENNReal.ofReal (sumAtoms (atGen m θ) η) =
      sumAtoms (atGen m (fun x => ENNReal.ofReal (θ x))) η := by
  induction η using Multiset.induction_on with
  | empty => simp
  | cons p η ih =>
    have hp : 0 ≤ atGen m θ p := by by_cases h : p.1 = m <;> simp [atGen, h, hθ]
    rw [sumAtoms_cons, sumAtoms_cons, ENNReal.ofReal_add hp (nonneg_atoms m hθ η), ih]
    by_cases h : p.1 = m <;> simp [atGen, h]

private theorem integral_intensity_nonneg (P : Measure Ω) (X : Ω → Config E) (m : ℕ)
    (hX : AEMeasurable (fun ω => empirical m (X ω)) P) {θ : E → ℝ} (hm : Measurable θ)
    (hn : ∀ x, 0 ≤ θ x) (hi : Integrable θ (intensity P X m))
    (hj : Integrable (fun ω => sumAtoms (atGen m θ) (X ω)) P) :
    ∫ x, θ x ∂(intensity P X m) = moment P X (atGen m θ) := by
  have hn' : ∀ ω, 0 ≤ sumAtoms (atGen m θ) (X ω) := fun ω => nonneg_atoms m hn (X ω)
  have h : ENNReal.ofReal (∫ x, θ x ∂(intensity P X m)) =
      ENNReal.ofReal (moment P X (atGen m θ)) := calc
    _ = ∫⁻ x, ENNReal.ofReal (θ x) ∂(intensity P X m) :=
      ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn)
    _ = ∫⁻ ω, sumAtoms (atGen m (fun x => ENNReal.ofReal (θ x))) (X ω) ∂P :=
      lintegral_intensity P X m hX (g := fun x => ENNReal.ofReal (θ x))
        (ENNReal.measurable_ofReal.comp hm)
    _ = ∫⁻ ω, ENNReal.ofReal (sumAtoms (atGen m θ) (X ω)) ∂P :=
      lintegral_congr_ae (ae_of_all _ fun ω => (ofReal_atoms m hn (X ω)).symm)
    _ = _ := (ofReal_integral_eq_lintegral_ofReal hj (ae_of_all _ hn')).symm
  have hleft : 0 ≤ ∫ x, θ x ∂(intensity P X m) := integral_nonneg hn
  have hright : 0 ≤ moment P X (atGen m θ) := integral_nonneg hn'
  simpa only [ENNReal.toReal_ofReal hleft, ENNReal.toReal_ofReal hright] using
    congrArg ENNReal.toReal h

/-- If `ω ↦ empirical m (X ω)` is a.e.-measurable for `P`, `intensity P X m` is finite, the
population size `ω ↦ |X ω|` is integrable, and `ω ↦ ∑_{(m, x) ∈ X ω} g x` is a.e.-strongly
measurable for every measurable `g`, then for every measurable `θ` with `|θ x| ≤ K`,
`∫ θ d(intensity P X m) = moment P X (atGen m θ)`. -/
theorem integral_intensity (P : Measure Ω) (X : Ω → Config E) (m : ℕ)
    (hX : AEMeasurable (fun ω => empirical m (X ω)) P) [IsFiniteMeasure (intensity P X m)]
    (hN : Integrable (fun ω => ((X ω).card : ℝ)) P)
    (hobs : ∀ g : E → ℝ, Measurable g →
      AEStronglyMeasurable (fun ω => sumAtoms (atGen m g) (X ω)) P)
    {θ : E → ℝ} (hm : Measurable θ) {K : ℝ} (hK : 0 ≤ K) (hb : ∀ x, |θ x| ≤ K) :
    ∫ x, θ x ∂(intensity P X m) = moment P X (atGen m θ) := by
  have bounded (g : E → ℝ) (hg : Measurable g) {C : ℝ} (h : ∀ x, |g x| ≤ C) :
      Integrable g (intensity P X m) :=
    (integrable_const (μ := intensity P X m) C).mono' hg.aestronglyMeasurable
      (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using h x)
  have hi := bounded θ hm hb
  have hint (g : E → ℝ) (hg : Measurable g) (C : ℝ) (hC : 0 ≤ C) (h : ∀ x, |g x| ≤ C) :
      Integrable (fun ω => sumAtoms (atGen m g) (X ω)) P := by
    refine integrable_sumAtoms (f := atGen m g) (C := C) hN ?_ (hobs g hg)
    intro p; by_cases hp : p.1 = m <;> simp [atGen, hp, h, hC]
  have it := hint θ hm K hK hb
  have ic := hint (fun _ => K) measurable_const K hK (fun _ => (abs_of_nonneg hK).le)
  have hc : (∫ _, K ∂(intensity P X m)) = moment P X (atGen m (fun _ => K)) :=
    integral_intensity_nonneg P X m hX (θ := fun _ => K) measurable_const (fun _ => hK)
      (integrable_const K) ic
  have ha : atGen m (fun x => θ x + K) = fun p => atGen m θ p + atGen m (fun _ => K) p := by
    funext p; by_cases hp : p.1 = m <;> simp [atGen, hp]
  have ha' (η : Config E) : sumAtoms (atGen m (fun x => θ x + K)) η =
      sumAtoms (atGen m θ) η + sumAtoms (atGen m (fun _ => K)) η := by rw [ha, sumAtoms_add]
  have hshift (x : E) : 0 ≤ θ x + K := by linarith [(abs_le.mp (hb x)).1]
  have hsBound (x : E) : |θ x + K| ≤ K + K :=
    (abs_add_le _ _).trans (add_le_add (hb x) (abs_of_nonneg hK).le)
  have hsMeas : Measurable (fun x => θ x + K) := hm.add measurable_const
  have hs := integral_intensity_nonneg P X m hX (θ := fun x => θ x + K) hsMeas hshift
    (bounded _ hsMeas hsBound) (hint _ hsMeas _ (add_nonneg hK hK) hsBound)
  have hsum : (∫ x, θ x ∂(intensity P X m)) + (∫ _, K ∂(intensity P X m)) =
      moment P X (atGen m θ) + moment P X (atGen m (fun _ => K)) := calc
    _ = ∫ x, θ x + K ∂(intensity P X m) := (integral_add hi (integrable_const K)).symm
    _ = moment P X (atGen m (fun x => θ x + K)) := hs
    _ = ∫ ω, sumAtoms (atGen m θ) (X ω) + sumAtoms (atGen m (fun _ => K)) (X ω) ∂P :=
      integral_congr_ae (ae_of_all _ fun ω => ha' (X ω))
    _ = _ := integral_add it ic
  rw [hc] at hsum
  exact add_right_cancel hsum

end MathlibExt.Probability.MarkedBranching
