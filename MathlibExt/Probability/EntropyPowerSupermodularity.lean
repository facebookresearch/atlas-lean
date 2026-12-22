/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Entropy powers of sums of independent real variables are not supermodular (AIM, Madiman)

AIM workshop on algorithmic convex geometry, Problem 6 (M. Madiman): for independent real random
variables `X₁, X₂, X₃` with densities, is
`e^{2H(X₁+X₂+X₃)} + e^{2H(X₂)} ≥ e^{2H(X₁+X₂)} + e^{2H(X₂+X₃)}`? Madiman and Ghassemi showed that it
is not, already for log-concave variables.
-/

module

public import Mathlib.Probability.Density
public import MathlibExt.Probability.Geometry.IsotropicConstant
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration
import MathlibExt.Analysis.InnerProductSpace.LineIsometry
import MathlibExt.Probability.Distributions.GaussianDensity
import MathlibExt.Probability.Distributions.Uniform
import MathlibExt.Probability.Geometry.LogConcaveUniform
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Probability.EntropyPowerSupermodularityAIMConvexGeometryProblem25Wanted

/-!
Source: Problems from the AIM Workshop on Algorithmic Convex Geometry (compiled by N. Goyal),
Problem 6 (M. Madiman), https://aimath.org/WWN/convexgeometry/convexgeometry.pdf. UnsolvedMath
record UM-20001293 (`AIM-CONVEX_GEOMETRY-0025`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Real random variables take values in `ℝ¹ = EuclideanSpace ℝ (Fin 1)` so that `MathlibExt`'s
differential entropy `H(f) = -∫ f log f` of a Lebesgue density applies; `H(X)` is the entropy of the
density (`pdf`) of `X`. The claim is stated for independent `X₁, X₂, X₃` with densities whose sums
appearing in the inequality have finite entropy (integrable `f log f`), so that every `e^{2H}` is a
genuine entropy power; a refutation must then exhibit such variables. Gaussians give equality (the
list's remark).
-/

open MeasureTheory ProbabilityTheory

/-- `HasPDF X P volume` and integrability of `f log f` for `f x = (pdf X P volume x).toReal`: the
law of `X` (valued in `ℝ¹ = EuclideanSpace ℝ (Fin 1)`) under `P` has the extended-valued density
`pdf X P volume` with respect to Lebesgue measure, and the entropy integrand `f log f` of its real
projection `f` is integrable. `f` is a density of the same law when `pdf X P volume` is finite
almost everywhere, in particular when `P` is finite, and a probability density when `P` is a
probability measure. -/
def HasFiniteEntropyDensity {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → EuclideanSpace ℝ (Fin 1)) : Prop :=
  HasPDF X P volume ∧
    Integrable (fun x => (pdf X P volume x).toReal * Real.log (pdf X P volume x).toReal) volume

/-- `-∫ f log f` for `f x = (pdf X P volume x).toReal`, defined with no density assumption: `pdf`
is the Radon–Nikodym derivative, with respect to Lebesgue measure, of the totalised pushforward
`P.map X` (a Dirac mass at an arbitrary point when `X` is not almost everywhere measurable and
`P ≠ 0`); that derivative is `0` without a Lebesgue decomposition, and `toReal` reads `∞` as `0`.
The integral is the real Bochner integral, `0` when `f log f` is not integrable, so the value is
then `0`: a variable with the probability density `1 / (x (log x)²)` on `x > e`, whose differential
entropy is `+∞`, gets `0`. When `HasPDF X P volume` holds, the extended-valued `pdf X P volume` is
a density of the law of `X` under `P`, and `f` is one when `pdf X P volume` is finite almost
everywhere (for instance for finite `P`). For a probability measure `P` with
`HasFiniteEntropyDensity P X`, `f` is a probability density and this is its finite differential
entropy `H(X) = -∫ f log f`. -/
noncomputable def entropy {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → EuclideanSpace ℝ (Fin 1)) : ℝ :=
  MathlibExt.Probability.IsotropicConstant.differentialEntropy fun x => (pdf X P volume x).toReal

/-- Madiman's question (AIM algorithmic convex geometry list, Problem 6): for independent real
random variables `X₁, X₂, X₃` with densities (and finite entropies),
`e^{2H(X₁+X₂+X₃)} + e^{2H(X₂)} ≥ e^{2H(X₁+X₂)} + e^{2H(X₂+X₃)}`. -/
def entropyPowerSupermodular : Prop :=
  ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
    (X₁ X₂ X₃ : Ω → EuclideanSpace ℝ (Fin 1)),
    iIndepFun ![X₁, X₂, X₃] P → HasPDF X₁ P volume → HasPDF X₂ P volume → HasPDF X₃ P volume →
    HasFiniteEntropyDensity P X₂ → HasFiniteEntropyDensity P (X₁ + X₂) →
    HasFiniteEntropyDensity P (X₂ + X₃) → HasFiniteEntropyDensity P (X₁ + X₂ + X₃) →
      Real.exp (2 * entropy P (X₁ + X₂)) + Real.exp (2 * entropy P (X₂ + X₃)) ≤
        Real.exp (2 * entropy P (X₁ + X₂ + X₃)) + Real.exp (2 * entropy P X₂)

open Set
open scoped ENNReal ProbabilityTheory
open MathlibExt.Analysis.InnerProductSpace.LineIsometry

private noncomputable def unitLaw : Measure ℝ := volume.restrict (Icc 0 1)

private instance : IsProbabilityMeasure unitLaw :=
  ⟨by simp [unitLaw, Real.volume_Icc]⟩

private abbrev Sample := Fin 3 → ℝ

private noncomputable def sampleLaw : Measure Sample := Measure.pi fun _ : Fin 3 => unitLaw

private instance : IsProbabilityMeasure sampleLaw := by unfold sampleLaw; infer_instance

private def coord (i : Fin 3) (ω : Sample) : ℝ := ω i

private lemma measurable_coord (i : Fin 3) : Measurable (coord i) := measurable_pi_apply i

private lemma coord_law (i : Fin 3) : HasLaw (coord i) unitLaw sampleLaw :=
  (measurePreserving_eval (fun _ : Fin 3 => unitLaw) i).hasLaw

private lemma coord_indep : iIndepFun coord sampleLaw :=
  iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id

private lemma sum_indep : IndepFun (coord 0 + coord 1) (coord 2) sampleLaw := by
  simpa using coord_indep.indepFun_finsetSum_of_notMem measurable_coord
    (s := {0, 1}) (i := 2) (by decide)

private noncomputable def box (x : ℝ) : ℝ := (Icc 0 1).indicator (fun _ => (1 : ℝ)) x

private lemma box_meas : Measurable box := measurable_const.indicator measurableSet_Icc

private lemma box_nonneg (x : ℝ) : 0 ≤ box x := by
  by_cases hx : x ∈ Icc (0 : ℝ) 1 <;> simp [box, hx]

private noncomputable abbrev dens (f : ℝ → ℝ) : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (f x)

private lemma unitLaw_density : unitLaw = volume.withDensity (dens box) := by
  have h : dens box = (Icc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ≥0∞)) := by
    funext x
    by_cases hx : x ∈ Icc (0 : ℝ) 1 <;> simp [dens, box, hx]
  simp only [unitLaw, h, withDensity_indicator measurableSet_Icc, withDensity_const, one_smul]

private noncomputable def triangle (x : ℝ) : ℝ := max 0 (min x (2 - x))

private lemma triangle_cont : Continuous triangle := by unfold triangle; fun_prop

private lemma triangle_nonneg (x : ℝ) : 0 ≤ triangle x := le_max_left _ _

private lemma triangle_left {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : triangle x = x := by
  rw [triangle, min_eq_left (by linarith [hx.2]), max_eq_right hx.1]

private lemma triangle_right {x : ℝ} (hx : x ∈ Icc (1 : ℝ) 2) : triangle x = 2 - x := by
  rw [triangle, min_eq_right (by linarith [hx.1]), max_eq_right (by linarith [hx.2])]

private lemma triangle_zero {x : ℝ} (hx : x ∉ Icc (0 : ℝ) 2) : triangle x = 0 := by
  simp only [mem_Icc, not_and_or, not_le] at hx
  rcases hx with hx | hx
  · exact max_eq_left ((min_le_left _ _).trans hx.le)
  · exact max_eq_left ((min_le_right _ _).trans (by linarith))

-- Convolving two interval indicators measures the overlap [0,1] ∩ [x-1,x].
private lemma box_overlap (x : ℝ) :
    (∫⁻ y, dens box y * dens box (-y + x)) = dens triangle x := by
  have h (y : ℝ) : dens box y * dens box (-y + x) =
      (Icc (max 0 (x - 1)) (min 1 x)).indicator (fun _ => (1 : ℝ≥0∞)) y := by
    have hm : y ∈ Icc (max 0 (x - 1)) (min 1 x) ↔
        y ∈ Icc (0 : ℝ) 1 ∧ -y + x ∈ Icc (0 : ℝ) 1 := by
      simp only [mem_Icc, max_le_iff, le_min_iff]; constructor <;> rintro ⟨⟨_, _⟩, _, _⟩ <;>
        constructor <;> constructor <;> linarith
    by_cases hy : y ∈ Icc (0 : ℝ) 1 <;> by_cases hxy : -y + x ∈ Icc (0 : ℝ) 1 <;>
      simp [dens, box, Set.indicator, hm, hy, hxy]
  simp_rw [h]
  rw [lintegral_indicator measurableSet_Icc, setLIntegral_one, Real.volume_Icc]
  unfold dens triangle
  by_cases hx : x ≤ 1
  · rw [min_eq_right hx, max_eq_left (by linarith), sub_zero,
      min_eq_left (by linarith)]
    by_cases h0 : 0 ≤ x
    · rw [max_eq_right h0]
    · simp [max_eq_left (le_of_not_ge h0), ENNReal.ofReal_of_nonpos (le_of_not_ge h0)]
  · have h1 := le_of_not_ge hx
    rw [min_eq_left h1, max_eq_right (by linarith), min_eq_right (by linarith),
      show 1 - (x - 1) = 2 - x by ring]
    by_cases h2 : 0 ≤ 2 - x
    · rw [max_eq_right h2]
    · simp [max_eq_left (le_of_not_ge h2), ENNReal.ofReal_of_nonpos (le_of_not_ge h2)]

private noncomputable def triple (x : ℝ) : ℝ := ∫ y in (x - 1)..x, triangle y

private lemma triple_cont : Continuous triple := by
  let F (x : ℝ) := ∫ y in (0 : ℝ)..x, triangle y
  have hF : Continuous F := intervalIntegral.continuous_primitive triangle_cont.intervalIntegrable 0
  have he : triple = fun x => F x - F (x - 1) := by
    funext x
    exact (intervalIntegral.integral_interval_sub_left (triangle_cont.intervalIntegrable 0 x)
      (triangle_cont.intervalIntegrable 0 (x - 1))).symm
  rw [he]
  exact hF.sub (hF.comp (continuous_id.sub continuous_const))

private lemma triple_nonneg (x : ℝ) : 0 ≤ triple x :=
  intervalIntegral.integral_nonneg (by linarith) (fun y _ => triangle_nonneg y)

private lemma triple_zero {x : ℝ} (hx : x ∉ Icc (0 : ℝ) 3) : triple x = 0 := by
  have h : ∀ y ∈ uIcc (x - 1) x, triangle y = 0 := by
    intro y hy
    rw [uIcc_of_le (by linarith)] at hy
    apply triangle_zero
    intro hmem
    exact hx ⟨by linarith [hy.2, hmem.1], by linarith [hy.1, hmem.2]⟩
  calc
    triple x = ∫ _ in (x - 1)..x, (0 : ℝ) := intervalIntegral.integral_congr h
    _ = 0 := by simp

private lemma triangle_box_overlap (x : ℝ) :
    (∫⁻ y, dens triangle y * dens box (-y + x)) = dens triple x := by
  have h (y : ℝ) : dens triangle y * dens box (-y + x) =
      (Icc (x - 1) x).indicator (dens triangle) y := by
    have he : -y + x ∈ Icc (0 : ℝ) 1 ↔ y ∈ Icc (x - 1) x := by
      simp only [mem_Icc]; constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith
    by_cases hy : y ∈ Icc (x - 1) x <;> simp [dens, box, Set.indicator, he, hy]
  simp_rw [h]
  rw [lintegral_indicator measurableSet_Icc,
    ← ofReal_integral_eq_lintegral_ofReal triangle_cont.integrableOn_Icc
      (ae_of_all _ triangle_nonneg), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : x - 1 ≤ x)]
  rfl

private lemma map_sum {X Y : Sample → ℝ} (hx : Measurable X) (hy : Measurable Y)
    (hi : IndepFun X Y sampleLaw) : sampleLaw.map (X + Y) = sampleLaw.map X ∗ sampleLaw.map Y := by
  change _ = ((sampleLaw.map X).prod (sampleLaw.map Y)).map (fun z : ℝ × ℝ => z.1 + z.2)
  rw [← hi.map_prod_eq_prod_map_map hx.aemeasurable hy.aemeasurable]
  exact (Measure.map_map (by fun_prop : Measurable fun z : ℝ × ℝ => z.1 + z.2) (hx.prodMk hy)).symm

private lemma pair_density {i j : Fin 3} (hij : i ≠ j) :
    sampleLaw.map (coord i + coord j) = volume.withDensity (dens triangle) := by
  rw [map_sum (measurable_coord i) (measurable_coord j) (coord_indep.indepFun hij),
    (coord_law i).map_eq, (coord_law j).map_eq, unitLaw_density,
    conv_withDensity_eq_lconvolution box_meas.ennreal_ofReal box_meas.ennreal_ofReal]
  exact withDensity_congr_ae (ae_of_all _ box_overlap)

private lemma triple_density : sampleLaw.map (coord 0 + coord 1 + coord 2) =
    volume.withDensity (dens triple) := by
  rw [map_sum ((measurable_coord 0).add (measurable_coord 1)) (measurable_coord 2) sum_indep,
    pair_density (show (0 : Fin 3) ≠ 1 by decide), (coord_law 2).map_eq, unitLaw_density,
    conv_withDensity_eq_lconvolution triangle_cont.measurable.ennreal_ofReal
      box_meas.ennreal_ofReal]
  exact withDensity_congr_ae (ae_of_all _ triangle_box_overlap)

private noncomputable def phi (t : ℝ) : ℝ := t * Real.log t

private lemma phi_cont : Continuous phi := by
  change Continuous (fun t : ℝ => t * Real.log t)
  simpa [Real.negMulLog_def] using Real.continuous_negMulLog.neg

private lemma compact_integrable {f : ℝ → ℝ} {a b : ℝ} (hc : Continuous f)
    (hz : ∀ x ∉ Icc a b, f x = 0) : Integrable f :=
  hc.integrable_of_hasCompactSupport (HasCompactSupport.intro' isCompact_Icc isClosed_Icc hz)

private lemma box_phi (x : ℝ) : phi (box x) = 0 := by
  by_cases hx : x ∈ Icc (0 : ℝ) 1 <;> simp [phi, box, hx]

private lemma triangle_phi_int : Integrable (phi ∘ triangle) := by
  apply compact_integrable (phi_cont.comp triangle_cont) (a := 0) (b := 2)
  intro x hx
  simp [triangle_zero hx, phi]

private lemma triple_phi_int : Integrable (phi ∘ triple) := by
  apply compact_integrable (phi_cont.comp triple_cont) (a := 0) (b := 3)
  intro x hx
  simp [triple_zero hx, phi]

-- The primitive is continuous even at zero, although log itself is not.
private lemma integral_phi_unit : (∫ x in (0 : ℝ)..1, phi x) = -(1 / 4) := by
  let F (x : ℝ) := x ^ 2 * Real.log x / 2 - x ^ 2 / 4
  have he : F = fun x => x * phi x / 2 - x ^ 2 / 4 := by
    funext x; dsimp [F, phi]; ring
  have hc : Continuous F := by
    rw [he]
    exact ((continuous_id.mul phi_cont).div_const 2).sub ((continuous_id.pow 2).div_const 4)
  have hd (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : HasDerivAt F (phi x) x := by
    have h := ((((hasDerivAt_id x).pow 2).mul (Real.hasDerivAt_log hx.1.ne')).div_const 2).sub
      (((hasDerivAt_id x).pow 2).div_const 4)
    apply h.congr_deriv
    change (2 * x ^ (2 - 1 : ℕ) * 1 * Real.log x + x ^ 2 * x⁻¹) / 2 -
      2 * x ^ (2 - 1 : ℕ) * 1 / 4 = x * Real.log x
    field_simp [hx.1.ne']; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc.continuousOn hd
    (phi_cont.intervalIntegrable 0 1)]
  norm_num [F]

private lemma triangle_entropy : -(∫ x, phi (triangle x)) = 1 / 2 := by
  have hz (x : ℝ) (hx : x ∉ Icc (0 : ℝ) 2) : phi (triangle x) = 0 := by
    simp [triangle_zero hx, phi]
  have hL : (∫ x in (0 : ℝ)..1, phi (triangle x)) = -(1 / 4) := by
    rw [← integral_phi_unit]
    apply intervalIntegral.integral_congr
    intro x hx
    exact congrArg phi (triangle_left (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hx))
  have hR : (∫ x in (1 : ℝ)..2, phi (triangle x)) = -(1 / 4) := by
    calc
      _ = ∫ x in (1 : ℝ)..2, phi (2 - x) := by
        apply intervalIntegral.integral_congr
        intro x hx
        exact congrArg phi (triangle_right (uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2) ▸ hx))
      _ = ∫ x in (0 : ℝ)..1, phi x := by
        simpa only [sub_self, show (2 : ℝ) - 1 = 1 by norm_num] using
          intervalIntegral.integral_comp_sub_left (a := (1 : ℝ)) (b := 2) phi 2
      _ = _ := integral_phi_unit
  have hc : Continuous (fun x => phi (triangle x)) := phi_cont.comp triangle_cont
  have hjoin : (∫ x in (0 : ℝ)..1, phi (triangle x)) + (∫ x in (1 : ℝ)..2, phi (triangle x)) =
      ∫ x in (0 : ℝ)..2, phi (triangle x) :=
    intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 1)
      (hc.intervalIntegrable 1 2)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2), ← hjoin, hL, hR]
  norm_num

private noncomputable abbrev liftLine (Y : Sample → ℝ) := fun ω => lineIsometry (Y ω)

-- Change variables in the law and the entropy integral using the same isometry.
private lemma lift_entropy {Y : Sample → ℝ} {f : ℝ → ℝ}
    (hY : Measurable Y) (hf : Measurable f) (hn : ∀ x, 0 ≤ f x)
    (hl : sampleLaw.map Y = volume.withDensity (dens f)) (hi : Integrable (phi ∘ f)) :
    HasFiniteEntropyDensity sampleLaw (liftLine Y) ∧
      entropy sampleLaw (liftLine Y) = -(∫ x, phi (f x)) := by
  let e := lineIsometry.toHomeomorph.toMeasurableEquiv
  let F := dens f ∘ e.symm
  have hm : Measurable F := hf.ennreal_ofReal.comp e.symm.measurable
  have hmap : sampleLaw.map (liftLine Y) = volume.withDensity F := by
    change sampleLaw.map (e ∘ Y) = _
    rw [← Measure.map_map e.measurable hY, hl, MetaMathlibExt.map_withDensity_measurableEquiv]
    change (volume.map lineIsometry).withDensity F = _
    rw [lineIsometry.measurePreserving.map_eq]
  have : HasPDF (liftLine Y) sampleLaw volume := hasPDF_of_map_eq_withDensity
    (e.measurable.comp hY).aemeasurable _ hm.aemeasurable hmap
  have hpdf := (pdf.eq_of_map_eq_withDensity' (X := liftLine Y) _ hm.aemeasurable).1 hmap
  have hae : (fun x => phi (pdf (liftLine Y) sampleLaw volume x).toReal) =ᵐ[volume]
      fun x => phi (f (e.symm x)) := by
    filter_upwards [hpdf] with x hx
    rw [hx]; simp [F, dens, hn]
  have ht : Integrable (fun x => phi (f (e.symm x))) := by
    apply (lineIsometry.measurePreserving.integrable_comp_emb
      lineIsometry.toHomeomorph.measurableEmbedding).mp
    simpa [e, Function.comp_def] using hi
  refine ⟨⟨inferInstance, ht.congr hae.symm⟩, ?_⟩
  unfold entropy IsotropicConstant.differentialEntropy
  change -(∫ x, phi _) = _
  rw [integral_congr_ae hae, ← lineIsometry.measurePreserving.integral_comp
    lineIsometry.toHomeomorph.measurableEmbedding]
  simp [e]

private abbrev total := coord 0 + coord 1 + coord 2

private lemma coord_unif (i : Fin 3) : pdf.IsUniform (coord i) (Icc 0 1) sampleLaw := by
  have he : ProbabilityTheory.cond volume (Icc (0 : ℝ) 1) = unitLaw := by
    simp [ProbabilityTheory.cond, unitLaw, Real.volume_Icc]
  change HasLaw _ (ProbabilityTheory.cond _ _) _
  rw [he]; exact coord_law i

private lemma coord_L2 (i : Fin 3) : MemLp (coord i) 2 sampleLaw := by
  apply (memLp_two_iff_integrable_sq (measurable_coord i).aestronglyMeasurable).mpr
  exact (coord_law i).integrable_comp (f := fun x : ℝ => x ^ 2)
    (show Integrable (fun x : ℝ => x ^ 2) (volume.restrict (Icc 0 1)) from
      (continuous_id.pow 2).integrableOn_Icc)

private lemma total_second : (∫ x, triple x * (x - 3 / 2) ^ 2) = 1 / 4 := by
  have hm (i : Fin 3) : (∫ ω, coord i ω ∂sampleLaw) = 1 / 2 := by
    simpa using pdf.IsUniform.integral_of_Icc (by norm_num) (coord_unif i)
  have hv (i : Fin 3) : variance (coord i) sampleLaw = 1 / 12 := by
    simpa using pdf.IsUniform.variance_of_Icc (by norm_num) (coord_unif i)
  have hi (i : Fin 3) := (coord_L2 i).integrable (by norm_num)
  have hmean : (∫ ω, total ω ∂sampleLaw) = 3 / 2 := by
    have h01 : Integrable (fun ω => coord 0 ω + coord 1 ω) sampleLaw := (hi 0).add (hi 1)
    change (∫ ω, (coord 0 ω + coord 1 ω) + coord 2 ω ∂sampleLaw) = _
    rw [integral_add h01 (hi 2), integral_add (hi 0) (hi 1)]
    norm_num [hm]
  have hvar : variance total sampleLaw = 1 / 4 := by
    rw [show total = (coord 0 + coord 1) + coord 2 from rfl,
      IndepFun.variance_add ((coord_L2 0).add (coord_L2 1)) (coord_L2 2) sum_indep,
      IndepFun.variance_add (coord_L2 0) (coord_L2 1)
        (coord_indep.indepFun (by decide : (0 : Fin 3) ≠ 1)), hv, hv, hv]
    norm_num
  have htot : Measurable total :=
    ((measurable_coord 0).add (measurable_coord 1)).add (measurable_coord 2)
  rw [variance_eq_integral htot.aemeasurable, hmean] at hvar
  have hpush := integral_map (μ := sampleLaw) htot.aemeasurable
    (f := fun x : ℝ => (x - 3 / 2) ^ 2) (by fun_prop)
  rw [triple_density, integral_withDensity_eq_integral_toReal_smul
    triple_cont.measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hpush
  simpa [dens, ENNReal.toReal_ofReal (triple_nonneg _), smul_eq_mul] using hpush.trans hvar

private lemma triple_mass : (∫ x, triple x) = 1 := by
  have htot : Measurable total :=
    ((measurable_coord 0).add (measurable_coord 1)).add (measurable_coord 2)
  have hpush := integral_map (μ := sampleLaw) htot.aemeasurable (f := fun _ : ℝ => (1 : ℝ))
    (by fun_prop)
  rw [triple_density, integral_withDensity_eq_integral_toReal_smul
    triple_cont.measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hpush
  simpa [dens, ENNReal.toReal_ofReal (triple_nonneg _), smul_eq_mul] using hpush

-- The tangent bound log u ≤ u - 1 also gives the desired inequality where f vanishes.
private lemma gibbs_point {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    a * Real.log b - phi a ≤ b - a := by
  rcases ha.eq_or_lt with he | ha
  · rw [← he]; simp [phi, hb.le]
  · have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hb ha)) ha.le
    rw [Real.log_div hb.ne' ha.ne', mul_sub, mul_sub, mul_one,
      show a * (b / a) = b by field_simp] at h
    exact h

private lemma triple_entropy_upper :
    2 * (-(∫ x, phi (triple x))) ≤ Real.log (Real.pi / 2) + 1 := by
  let g := gaussianPDFReal (3 / 2) (1 / 4)
  have gn (x : ℝ) : 0 < g x := gaussianPDFReal_pos _ _ x (by norm_num)
  have gi : Integrable g := integrable_gaussianPDFReal _ _
  have gm : (∫ x, g x) = 1 := integral_gaussianPDFReal_eq_one _ (by norm_num)
  have gl (x : ℝ) : Real.log (g x) = -(Real.log (Real.pi / 2)) / 2 - 2 * (x - 3 / 2) ^ 2 := by
    have hdef := congrFun (gaussianPDFReal_def (3 / 2) (1 / 4)) x
    change g x = (Real.sqrt (2 * Real.pi * ((1 / 4 : NNReal) : ℝ)))⁻¹ *
      Real.exp (-((x - 3 / 2) ^ 2) / (2 * ((1 / 4 : NNReal) : ℝ))) at hdef
    have hcast : ((1 / 4 : NNReal) : ℝ) = 1 / 4 := by norm_num
    rw [hdef, hcast, show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring,
      Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_inv,
      Real.log_sqrt (by positivity), Real.log_exp]
    ring
  let C := -(Real.log (Real.pi / 2)) / 2
  have fi : Integrable triple := compact_integrable triple_cont fun _ => triple_zero
  have mi : Integrable (fun x : ℝ => triple x * (x - 3 / 2) ^ 2) := by
    apply compact_integrable (triple_cont.mul ((continuous_id.sub continuous_const).pow 2))
      (a := 0) (b := 3)
    intro x hx; simp [triple_zero hx]
  have le (x : ℝ) : triple x * C - triple x * (x - 3 / 2) ^ 2 * 2 - phi (triple x) ≤
      g x - triple x := by
    have h := gibbs_point (triple_nonneg x) (gn x)
    rw [gl] at h
    dsimp [C]; linarith only [h]
  have hD : Integrable (fun x => triple x * C - triple x * (x - 3 / 2) ^ 2 * 2) :=
    (fi.mul_const C).sub (mi.mul_const 2)
  have hphi : Integrable (fun x => phi (triple x)) := triple_phi_int
  have h := integral_mono (hD.sub hphi) (gi.sub fi) le
  have split₁ : (∫ x, triple x * C - triple x * (x - 3 / 2) ^ 2 * 2 - phi (triple x)) =
      (∫ x, triple x * C - triple x * (x - 3 / 2) ^ 2 * 2) - ∫ x, phi (triple x) :=
    integral_sub hD hphi
  have split₂ : (∫ x, triple x * C - triple x * (x - 3 / 2) ^ 2 * 2) =
      (∫ x, triple x * C) - ∫ x, triple x * (x - 3 / 2) ^ 2 * 2 :=
    integral_sub (fi.mul_const C) (mi.mul_const 2)
  change (∫ x, triple x * C - triple x * (x - 3 / 2) ^ 2 * 2 - phi (triple x)) ≤
    ∫ x, g x - triple x at h
  rw [split₁, split₂, integral_sub gi fi, integral_mul_const, integral_mul_const,
    triple_mass, total_second, gm] at h
  dsimp [C] at h
  linarith

private lemma strict_power_gap :
    Real.exp (2 * (-(∫ x, phi (triple x)))) + 1 < Real.exp 1 + Real.exp 1 := by
  have h := Real.exp_le_exp.mpr triple_entropy_upper
  rw [Real.exp_add, Real.exp_log (by positivity)] at h
  have hπ : Real.pi < 3.15 := Real.pi_lt_d2
  have he : 2.7 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hp := mul_lt_mul_of_pos_right hπ (Real.exp_pos 1)
  linarith

/--
Resolved false: there are independent real random variables with (log-concave) densities and
`e^{2H(X₁+X₂+X₃)} + e^{2H(X₂)} < e^{2H(X₁+X₂)} + e^{2H(X₂+X₃)}`. Madiman-Ghassemi, Proposition 4:
'There exist independent ℝ-valued random variables X, Y, Z, each with log-concave distributions,
such that e^{2h(X+Y+Z)} + e^{2h(Z)} < e^{2h(X+Z)} + e^{2h(Y+Z)}. In particular, the answer to
Question 1 is negative, already in dimension 1' (take X₁ = X, X₂ = Z, X₃ = Y); log-concave densities
and their convolutions have finite entropy. Source: Problems from the AIM Workshop on Algorithmic
Convex Geometry (compiled by N. Goyal), Problem 6 (M. Madiman),
https://aimath.org/WWN/convexgeometry/convexgeometry.pdf; resolution: M. Madiman and F. Ghassemi,
Combinatorial entropy power inequalities: a preliminary study of the Stam region, IEEE Trans.
Inform. Theory 65 (2019), no. 3, 1375-1386, arXiv:1704.01177, §IV (Discussion of a question),
Question 1 and Proposition 4, https://doi.org/10.1109/TIT.2018.2854545.
-/
public theorem entropyPowerSupermodular_refuted : ¬ entropyPowerSupermodular := by
  intro hs
  let X (i : Fin 3) := liftLine (coord i)
  have hind : iIndepFun ![X 0, X 1, X 2] sampleLaw := by
    have he : ![X 0, X 1, X 2] = X := by funext i; fin_cases i <;> rfl
    rw [he]
    exact iIndepFun_pi (μ := fun _ : Fin 3 => unitLaw) (X := fun _ => lineIsometry)
      (fun _ => lineIsometry.continuous.measurable.aemeasurable)
  have hbox (i : Fin 3) : HasFiniteEntropyDensity sampleLaw (X i) ∧
      entropy sampleLaw (X i) = 0 := by
    have h := lift_entropy (measurable_coord i) box_meas box_nonneg
      ((coord_law i).map_eq.trans unitLaw_density) (by simp [Function.comp_def, box_phi])
    simpa only [box_phi, integral_zero, neg_zero] using h
  have hadd (Y Z : Sample → ℝ) : liftLine (Y + Z) = liftLine Y + liftLine Z := by
    funext ω; exact lineIsometry.map_add _ _
  have hpair (i j : Fin 3) (hne : i ≠ j) : HasFiniteEntropyDensity sampleLaw (X i + X j) ∧
      entropy sampleLaw (X i + X j) = 1 / 2 := by
    have h := lift_entropy ((measurable_coord i).add (measurable_coord j)) triangle_cont.measurable
      triangle_nonneg (pair_density hne) triangle_phi_int
    rw [hadd, triangle_entropy] at h
    exact h
  have hall := lift_entropy
    (((measurable_coord 0).add (measurable_coord 1)).add (measurable_coord 2))
    triple_cont.measurable triple_nonneg triple_density triple_phi_int
  rw [hadd, hadd] at hall
  obtain ⟨h01, e01⟩ := hpair 0 1 (by decide)
  obtain ⟨h12, e12⟩ := hpair 1 2 (by decide)
  have h := hs Sample inferInstance sampleLaw inferInstance (X 0) (X 1) (X 2) hind
    (hbox 0).1.1 (hbox 1).1.1 (hbox 2).1.1 (hbox 1).1 h01 h12 hall.1
  rw [e01, e12, (hbox 1).2, hall.2] at h
  norm_num only [mul_zero, Real.exp_zero, show (2 : ℝ) * (1 / 2) = 1 by norm_num] at h
  exact (not_lt_of_ge h) strict_power_gap

end MathlibExt.Probability.EntropyPowerSupermodularityAIMConvexGeometryProblem25Wanted
