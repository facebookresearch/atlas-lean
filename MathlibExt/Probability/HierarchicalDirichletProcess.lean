/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PoissonDirichlet
public import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.Probability.Independence.InfinitePi
import MathlibExt.Probability.Distributions.BetaMoments

/-!
# The hierarchical Dirichlet process: the weights of one group

The **hierarchical Dirichlet process** (HDP) of Teh, Jordan, Beal and Blei (2006) is a Dirichlet
process whose base measure is itself drawn from a Dirichlet process. Feng and Paguyo (2025, §1)
give the weights of one group by a conditional stick-breaking construction, with a level one
concentration `α > 0` and a level two concentration `β > 0`:

* `V = (V₀, V₁, …)` has the GEM(α) law (`gemMeasure α hα`): `V_n = U_n ∏_{k<n} (1 - U_k)` for
  i.i.d. `U_k ∼ Beta(1, α)`;
* given `V`, the proportions `W₀, W₁, …` are independent, with
  `W_n ∼ Beta(β V_n, β (1 - ∑_{k ≤ n} V_k))` (`hdpBreakKernel β`);
* the weights are `Z_n = W_n ∏_{k<n} (1 - W_k)` (`stickWeight W n`).

`hdpWeightMeasure α hα β` is the law of `Z = (Z₀, Z₁, …)` on `ℕ → ℝ`. Indices start at `0`, so
`V_n`, `W_n` and `Z_n` here are `V_{n+1}`, `W_{n+1}` and `Z_{n+1}` in Feng–Paguyo's notation.
Placing the weights at i.i.d. atoms `ξ_n` drawn from a diffuse law gives the HDP itself,
`∑ₙ Z_n δ_{ξ_n}` (Feng–Paguyo, §1); statistics of the HDP such as its homozygosity are functions
of the weights alone.

A Beta law needs positive parameters. When a parameter of `W_n` is not positive, the factor of
`hdpBreakKernel β` is the Dirac mass at `0` instead (`hdpBreakLaw`). For `β > 0` this happens only
on a GEM(α)-null set of base weights: almost every GEM(α) sequence has positive entries and partial
sums below `1` (`ae_gemMeasure_pos`), so that almost surely every factor is the Beta law above
(`ae_hdpBreakLaw_eq_betaMeasure`).

## Main results

* `Real.measurable_Gamma`, `ProbabilityTheory.measurable_betaMeasure`: the Gamma function is
  measurable, and so is the Beta law as a function of its two parameters;
* `MeasureTheory.Measure.measurable_infinitePi`: the infinite product of a family of probability
  measures depends measurably on a parameter when each factor does;
* `ProbabilityTheory.hdpBreakKernel`, `ProbabilityTheory.hdpWeightMeasure`: the conditional law of
  the proportions and the law of the weights, a Markov kernel and a probability measure;
* `ProbabilityTheory.ae_gemMeasure_pos`, `ProbabilityTheory.ae_hdpBreakLaw_eq_betaMeasure`;
* `ProbabilityTheory.ae_hdpWeightMeasure_mem_Icc`, `ProbabilityTheory.ae_hasSum_hdpWeightMeasure`:
  the weights lie in `[0, 1]` and, for `β > 0`, sum to `1` almost surely.

## References

* Y. W. Teh, M. I. Jordan, M. J. Beal, D. M. Blei, *Hierarchical Dirichlet processes*, J. Amer.
  Statist. Assoc. 101 (2006), 1566–1581.
* S. Feng, J. E. Paguyo, *Central limit theorems associated with the hierarchical Dirichlet
  process*, Stochastic Process. Appl. 190 (2025), 104767, §1; arXiv:2404.16034v2.
-/

@[expose] public section

open MeasureTheory Filter Finset Topology
open scoped ENNReal

/-! ### Measurability of the Gamma function and of infinite products -/

/-- The real Gamma function is measurable: it is continuous off the nonpositive integers. -/
@[fun_prop]
theorem Real.measurable_Gamma : Measurable Real.Gamma := by
  refine measurable_of_countable_not_continuousAt
    ((Set.countable_range fun n : ℕ ↦ -(n : ℝ)).mono fun s hs ↦ ?_)
  by_contra h
  exact hs (Real.differentiableAt_Gamma fun m hm ↦ h ⟨m, hm.symm⟩).continuousAt

/-- The infinite product of a family of probability measures depends measurably on a parameter
`a` (for the Giry σ-algebras) when each factor `μ a i` does. -/
theorem MeasureTheory.Measure.measurable_infinitePi {α ι : Type*} [MeasurableSpace α]
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)] {μ : α → (i : ι) → Measure (X i)}
    [∀ a i, IsProbabilityMeasure (μ a i)] (hμ : ∀ i, Measurable fun a ↦ μ a i) :
    Measurable fun a ↦ Measure.infinitePi (μ a) := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    generateFrom_squareCylinders.symm
    (isPiSystem_squareCylinders (fun _ ↦ MeasurableSpace.isPiSystem_measurableSet)
      fun _ ↦ MeasurableSet.univ) ?_
  rintro _ ⟨s, t, ht, rfl⟩
  simp only [Set.mem_univ_pi, Set.mem_ofPred_eq] at ht
  simp_rw [Measure.infinitePi_pi _ fun i _ ↦ ht i]
  exact Finset.measurable_prod _ fun i _ ↦ (Measure.measurable_coe (ht i)).comp (hμ i)

namespace ProbabilityTheory

/-! ### The Beta law as a function of its parameters -/

/-- The Beta density `betaPDF a b x` is jointly measurable in the parameters `(a, b)` and the
point `x`. -/
theorem measurable_betaPDF_uncurry :
    Measurable fun p : (ℝ × ℝ) × ℝ ↦ betaPDF p.1.1 p.1.2 p.2 := by
  unfold betaPDF betaPDFReal beta
  refine ENNReal.measurable_ofReal.comp (Measurable.ite ?_ (by fun_prop) measurable_const)
  exact (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd measurable_const)

/-- The Beta law `betaMeasure a b` depends measurably on its parameters `(a, b)`, for the Giry
σ-algebra on `Measure ℝ`. This holds for all real `a, b`, including those for which
`betaMeasure a b` is not a probability measure. -/
theorem measurable_betaMeasure : Measurable fun p : ℝ × ℝ ↦ betaMeasure p.1 p.2 := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  simp_rw [betaMeasure, withDensity_apply _ hs, ← lintegral_indicator hs]
  exact (measurable_betaPDF_uncurry.indicator (measurable_snd hs)).lintegral_prod_right'

/-- Almost every point of `Beta(a, b)` lies in the open interval `(0, 1)`, for all real `a, b`
(the density vanishes outside it). -/
theorem ae_mem_Ioo_betaMeasure (a b : ℝ) : ∀ᵐ x ∂betaMeasure a b, x ∈ Set.Ioo (0 : ℝ) 1 := by
  have hs : MeasurableSet {x : ℝ | ¬x ∈ Set.Ioo (0 : ℝ) 1} := measurableSet_Ioo.compl
  rw [ae_iff, betaMeasure, withDensity_apply _ hs]
  refine (setLIntegral_congr_fun hs fun x hx ↦ ?_).trans lintegral_zero
  simp only [Set.mem_ofPred_eq, Set.mem_Ioo, not_and_or, not_lt] at hx
  rcases hx with hx | hx
  · exact betaPDF_eq_zero_of_nonpos hx
  · exact betaPDF_eq_zero_of_one_le hx

/-! ### The conditional law of the proportions -/

/-- The conditional law of the `n`-th proportion `W_n` of the weights of the hierarchical
Dirichlet process with level two concentration `β`, given the level one (GEM) weights `v`, indexed
from `0`: `Beta(β v_n, β (1 - ∑_{k ≤ n} v_k))` when both parameters are positive, and the Dirac
mass at `0` otherwise. -/
noncomputable def hdpBreakLaw (β : ℝ) (v : ℕ → ℝ) (n : ℕ) : Measure ℝ :=
  if 0 < β * v n ∧ 0 < β * (1 - ∑ k ∈ range (n + 1), v k) then
    betaMeasure (β * v n) (β * (1 - ∑ k ∈ range (n + 1), v k))
  else Measure.dirac 0

instance isProbabilityMeasure_hdpBreakLaw (β : ℝ) (v : ℕ → ℝ) (n : ℕ) :
    IsProbabilityMeasure (hdpBreakLaw β v n) := by
  unfold hdpBreakLaw
  split_ifs with h
  · exact isProbabilityMeasureBeta h.1 h.2
  · infer_instance

/-- The law `hdpBreakLaw β v n` depends measurably on the base weights `v`. -/
theorem measurable_hdpBreakLaw (β : ℝ) (n : ℕ) : Measurable fun v ↦ hdpBreakLaw β v n := by
  have hp : Measurable fun v : ℕ → ℝ ↦ (β * v n, β * (1 - ∑ k ∈ range (n + 1), v k)) := by
    fun_prop
  -- Elaborated without its expected type, which would send the unifier into `betaMeasure`.
  have hm := measurable_betaMeasure.comp hp
  have hs : MeasurableSet
      {v : ℕ → ℝ | 0 < β * v n ∧ 0 < β * (1 - ∑ k ∈ range (n + 1), v k)} :=
    (measurableSet_lt measurable_const hp.fst).inter (measurableSet_lt measurable_const hp.snd)
  unfold hdpBreakLaw
  exact Measurable.ite hs hm measurable_const

/-- Each law `hdpBreakLaw β v n` is concentrated on `[0, 1]`. -/
theorem ae_mem_Icc_hdpBreakLaw (β : ℝ) (v : ℕ → ℝ) (n : ℕ) :
    ∀ᵐ x ∂hdpBreakLaw β v n, x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold hdpBreakLaw
  split_ifs
  · exact ae_mem_Icc_betaMeasure _ _
  · exact (ae_dirac_iff measurableSet_Icc).2 ⟨le_rfl, zero_le_one⟩

/-- For `β > 0`, `v_n > 0` and `∑_{k ≤ n} v_k < 1`, the mean of `hdpBreakLaw β v n` is
`v_n / (1 - ∑_{k<n} v_k)`. -/
private theorem integral_id_hdpBreakLaw {β : ℝ} (hβ : 0 < β) {v : ℕ → ℝ} {n : ℕ}
    (hv : 0 < v n ∧ 0 < 1 - ∑ k ∈ range (n + 1), v k) :
    ∫ x, x ∂hdpBreakLaw β v n = v n / (1 - ∑ k ∈ range n, v k) := by
  rw [hdpBreakLaw, ite_eq_left ⟨mul_pos hβ hv.1, mul_pos hβ hv.2⟩,
    integral_id_betaMeasure (mul_pos hβ hv.1) (mul_pos hβ hv.2)]
  have h2 := hv.2
  rw [sum_range_succ] at h2 ⊢
  rw [div_eq_div_iff (by nlinarith) (by linarith)]
  ring

/-- The conditional law of the proportions `W = (W₀, W₁, …)` of the weights of the hierarchical
Dirichlet process with level two concentration `β`, given the level one (GEM) weights `v`: the
`W_n` are independent, with laws `hdpBreakLaw β v n`. -/
noncomputable def hdpBreakKernel (β : ℝ) : Kernel (ℕ → ℝ) (ℕ → ℝ) where
  toFun v := Measure.infinitePi (hdpBreakLaw β v)
  measurable' := Measure.measurable_infinitePi (measurable_hdpBreakLaw β)

/-- The value of `hdpBreakKernel β` at the base weights `v`: the product of the laws
`hdpBreakLaw β v n`. -/
theorem hdpBreakKernel_apply (β : ℝ) (v : ℕ → ℝ) :
    hdpBreakKernel β v = Measure.infinitePi (hdpBreakLaw β v) :=
  rfl

instance isMarkovKernel_hdpBreakKernel (β : ℝ) : IsMarkovKernel (hdpBreakKernel β) :=
  ⟨fun v ↦ by rw [hdpBreakKernel_apply]; infer_instance⟩

/-! ### The law of the weights -/

/-- The law of the weights `Z = (Z₀, Z₁, …)` of one group of the **hierarchical Dirichlet
process** with level one concentration `α > 0` and level two concentration `β` (Feng–Paguyo 2025,
§1): `Z_n = W_n ∏_{k<n} (1 - W_k)` (`stickWeight W n`), where `V` has the GEM(α) law and, given
`V`, the proportions `W_n` are independent with laws `hdpBreakLaw β V n` (`hdpBreakKernel β`).
For `β > 0` these laws are almost surely `Beta(β V_n, β (1 - ∑_{k ≤ n} V_k))`
(`ae_hdpBreakLaw_eq_betaMeasure`); for `β ≤ 0` they are all `δ₀`, and every weight is `0`.
Indices start at `0`. -/
noncomputable def hdpWeightMeasure (α : ℝ) (hα : 0 < α) (β : ℝ) : Measure (ℕ → ℝ) :=
  (hdpBreakKernel β ∘ₘ gemMeasure α hα).map fun w k ↦ stickWeight w k

instance isProbabilityMeasure_hdpWeightMeasure (α : ℝ) (hα : 0 < α) (β : ℝ) :
    IsProbabilityMeasure (hdpWeightMeasure α hα β) :=
  (Measure.isProbabilityMeasure_map_iff measurable_stickWeight_seq.aemeasurable).2 inferInstance

/-- **GEM weights are positive, with partial sums below `1`.** For `α > 0`, almost every GEM(α)
sequence `v` has `0 < v n` and `∑_{k ≤ n} v k < 1` for every `n`. -/
theorem ae_gemMeasure_pos (α : ℝ) (hα : 0 < α) :
    ∀ᵐ v ∂gemMeasure α hα, ∀ n, 0 < v n ∧ 0 < 1 - ∑ k ∈ range (n + 1), v k := by
  have := isProbabilityMeasureBeta zero_lt_one hα
  have hS : MeasurableSet {v : ℕ → ℝ | ∀ n, 0 < v n ∧ 0 < 1 - ∑ k ∈ range (n + 1), v k} := by
    simp only [Set.ofPred_forall, Set.ofPred_and]
    refine MeasurableSet.iInter fun n ↦ ?_
    have h1 : Measurable fun v : ℕ → ℝ ↦ v n := measurable_pi_apply n
    have h2 : Measurable fun v : ℕ → ℝ ↦ 1 - ∑ k ∈ range (n + 1), v k := by fun_prop
    exact (measurableSet_lt measurable_const h1).inter (measurableSet_lt measurable_const h2)
  rw [gemMeasure, ae_map_iff measurable_stickWeight_seq.aemeasurable hS]
  have hb : ∀ᵐ b ∂Measure.infinitePi fun _ : ℕ ↦ betaMeasure 1 α,
      ∀ k, b k ∈ Set.Ioo (0 : ℝ) 1 :=
    ae_all_iff.2 fun k ↦
      (measurePreserving_eval_infinitePi _ k).quasiMeasurePreserving.ae
        (ae_mem_Ioo_betaMeasure 1 α)
  filter_upwards [hb] with b hb n
  have hR : ∀ n, 0 < stickRemainder b n := fun n ↦
    prod_pos fun j _ ↦ sub_pos.2 (hb j).2
  refine ⟨mul_pos (hb n).1 (hR n), ?_⟩
  have h := sum_range_stickWeight_add_stickRemainder b (n + 1)
  linarith [hR (n + 1)]

/-- For `α > 0` and `β > 0` the Dirac fallback of `hdpBreakLaw` is almost never used: for
GEM(α)-almost every `v`, every `hdpBreakLaw β v n` is `Beta(β v_n, β (1 - ∑_{k ≤ n} v_k))`. -/
theorem ae_hdpBreakLaw_eq_betaMeasure (α : ℝ) (hα : 0 < α) {β : ℝ} (hβ : 0 < β) :
    ∀ᵐ v ∂gemMeasure α hα, ∀ n,
      hdpBreakLaw β v n = betaMeasure (β * v n) (β * (1 - ∑ k ∈ range (n + 1), v k)) := by
  filter_upwards [ae_gemMeasure_pos α hα] with v hv n
  rw [hdpBreakLaw, ite_eq_left ⟨mul_pos hβ (hv n).1, mul_pos hβ (hv n).2⟩]

/-- For `α > 0` and every `β`, the weights of the hierarchical Dirichlet process lie in `[0, 1]`
almost surely. -/
theorem ae_hdpWeightMeasure_mem_Icc (α : ℝ) (hα : 0 < α) (β : ℝ) :
    ∀ᵐ z ∂hdpWeightMeasure α hα β, ∀ n, z n ∈ Set.Icc (0 : ℝ) 1 := by
  have hS : MeasurableSet {z : ℕ → ℝ | ∀ n, z n ∈ Set.Icc (0 : ℝ) 1} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun n ↦ measurableSet_Icc.preimage (measurable_pi_apply n)
  have hW : ∀ᵐ w ∂hdpBreakKernel β ∘ₘ gemMeasure α hα, ∀ n, w n ∈ Set.Icc (0 : ℝ) 1 := by
    rw [Measure.ae_comp_iff hS]
    refine ae_of_all _ fun v ↦ ?_
    rw [hdpBreakKernel_apply]
    exact ae_all_iff.2 fun n ↦
      (measurePreserving_eval_infinitePi (hdpBreakLaw β v) n).quasiMeasurePreserving.ae
        (ae_mem_Icc_hdpBreakLaw β v n)
  rw [hdpWeightMeasure, ae_map_iff measurable_stickWeight_seq.aemeasurable hS]
  filter_upwards [hW] with w hw n
  exact ⟨stickWeight_nonneg hw n,
    (mul_le_of_le_one_left (stickRemainder_mem_Icc hw n).1 (hw n).2).trans
      (stickRemainder_mem_Icc hw n).2⟩

/-- **The weights of the hierarchical Dirichlet process sum to `1`** almost surely, for `α > 0`
and `β > 0`. Given base weights `v` with positive entries, partial sums below `1` and total sum
`1`, the mean leftover stick after `n` breaks is `∏_{j<n} (1 - E[W_j]) = 1 - ∑_{j<n} v_j`, which
tends to `0`. -/
theorem ae_hasSum_hdpWeightMeasure (α : ℝ) (hα : 0 < α) {β : ℝ} (hβ : 0 < β) :
    ∀ᵐ z ∂hdpWeightMeasure α hα β, HasSum z 1 := by
  set S : Set (ℕ → ℝ) := (⋂ k, {z : ℕ → ℝ | 0 ≤ z k}) ∩
    {z | Tendsto (fun n ↦ ∑ k ∈ range n, z k) atTop (𝓝 1)} with hS_def
  have hS : MeasurableSet S :=
    (MeasurableSet.iInter fun k ↦ measurableSet_le measurable_const (measurable_pi_apply k)).inter
      (measurableSet_tendsto (𝓝 1) fun n ↦ Finset.measurable_sum (range n) fun k _ ↦
        (measurable_pi_apply k : Measurable fun z : ℕ → ℝ ↦ z k))
  have key : ∀ᵐ w ∂hdpBreakKernel β ∘ₘ gemMeasure α hα, (fun k ↦ stickWeight w k) ∈ S := by
    rw [Measure.ae_comp_iff (measurable_stickWeight_seq hS)]
    filter_upwards [ae_gemMeasure_pos α hα, ae_hasSum_gemMeasure α hα] with v hv hsum
    rw [hdpBreakKernel_apply]
    -- The proportions are the coordinates of the product space; the atoms play no role.
    let P : StickBreakingProcess (Measure.infinitePi (hdpBreakLaw β v)) Unit :=
      { β := fun k w ↦ w k
        atom := fun _ _ ↦ ()
        H := Measure.dirac ()
        measurable_β := fun k ↦ measurable_pi_apply k
        measurable_atom := fun _ ↦ measurable_const
        ae_mem_Icc := fun k ↦
          (measurePreserving_eval_infinitePi (hdpBreakLaw β v) k).quasiMeasurePreserving.ae
            (ae_mem_Icc_hdpBreakLaw β v k)
        hasLaw_atom := fun _ ↦ ⟨measurable_const.aemeasurable, by simp⟩
        iIndepFun_β := iIndepFun_infinitePi fun _ ↦ measurable_id
        iIndepFun_atom := iIndepFun_infinitePi (X := fun _ (_ : ℝ) ↦ ()) fun _ ↦ measurable_const
        indepFun_β_atom := indepFun_const_right _ _ }
    have hmean : ∀ j, ∫ w, P.β j w ∂Measure.infinitePi (hdpBreakLaw β v) =
        v j / (1 - ∑ k ∈ range j, v k) := fun j ↦ by
      have h := integral_map (μ := Measure.infinitePi (hdpBreakLaw β v)) (φ := Function.eval j)
        (f := fun x : ℝ ↦ x) (measurable_pi_apply j).aemeasurable aestronglyMeasurable_id
      rw [(measurePreserving_eval_infinitePi (hdpBreakLaw β v) j).map_eq,
        integral_id_hdpBreakLaw hβ (hv j)] at h
      exact h.symm
    have hprod : ∀ n, ∏ j ∈ range n, (1 - ∫ w, P.β j w ∂Measure.infinitePi (hdpBreakLaw β v)) =
        1 - ∑ k ∈ range n, v k := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have hpos : 0 < 1 - ∑ k ∈ range n, v k := by
          rcases n with _ | n
          · simp
          · exact (hv n).2
        rw [prod_range_succ, ih, hmean, sum_range_succ]
        field_simp
        ring
    have hlim : Tendsto
        (fun n ↦ ∏ j ∈ range n, (1 - ∫ w, P.β j w ∂Measure.infinitePi (hdpBreakLaw β v)))
        atTop (𝓝 0) := by
      simp_rw [hprod]
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hsum.2.tendsto_sum_nat
    filter_upwards [P.ae_hasSum_weight hlim, P.ae_weight_mem_Icc] with w hw hI
    exact ⟨Set.mem_iInter.2 fun k ↦ (hI k).1, hw.tendsto_sum_nat⟩
  have h : ∀ᵐ z ∂hdpWeightMeasure α hα β, z ∈ S := by
    rw [hdpWeightMeasure,
      ae_map_iff (p := fun z ↦ z ∈ S) measurable_stickWeight_seq.aemeasurable hS]
    exact key
  filter_upwards [h] with z hz
  exact (hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ Set.mem_iInter.1 hz.1 k) 1).2 hz.2

end ProbabilityTheory
