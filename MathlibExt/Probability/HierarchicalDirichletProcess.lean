/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.Measure.InfinitePiMeasurable
public import MathlibExt.Probability.PoissonDirichlet
public import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Independence.InfinitePi
import MathlibExt.Probability.Distributions.BetaMeasurable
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

* `ProbabilityTheory.hdpBreakKernel`, `ProbabilityTheory.hdpWeightMeasure`: the conditional law of
  the proportions and the law of the weights, a Markov kernel and a probability measure; the
  kernel is measurable because the Beta law is measurable in its parameters
  (`ProbabilityTheory.measurable_betaMeasure`) and so are infinite products
  (`MeasureTheory.Measure.measurable_infinitePi`);
* `ProbabilityTheory.ae_hdpBreakLaw_eq_betaMeasure`: for `β > 0` the Dirac fallback is almost
  never used, and `ProbabilityTheory.hdpWeightMeasure_of_nonpos`: for `β ≤ 0` the weights are `0`;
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

namespace ProbabilityTheory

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
(`ae_hdpBreakLaw_eq_betaMeasure`); for `β ≤ 0` the law of the weights is the Dirac mass at the
zero sequence (`hdpWeightMeasure_of_nonpos`). Indices start at `0`. -/
noncomputable def hdpWeightMeasure (α : ℝ) (hα : 0 < α) (β : ℝ) : Measure (ℕ → ℝ) :=
  (hdpBreakKernel β ∘ₘ gemMeasure α hα).map fun w k ↦ stickWeight w k

instance isProbabilityMeasure_hdpWeightMeasure (α : ℝ) (hα : 0 < α) (β : ℝ) :
    IsProbabilityMeasure (hdpWeightMeasure α hα β) :=
  (Measure.isProbabilityMeasure_map_iff measurable_stickWeight_seq.aemeasurable).2 inferInstance

/-- For `α > 0` and `β > 0` the Dirac fallback of `hdpBreakLaw` is almost never used: for
GEM(α)-almost every `v`, every `hdpBreakLaw β v n` is `Beta(β v_n, β (1 - ∑_{k ≤ n} v_k))`. -/
theorem ae_hdpBreakLaw_eq_betaMeasure (α : ℝ) (hα : 0 < α) {β : ℝ} (hβ : 0 < β) :
    ∀ᵐ v ∂gemMeasure α hα, ∀ n,
      hdpBreakLaw β v n = betaMeasure (β * v n) (β * (1 - ∑ k ∈ range (n + 1), v k)) := by
  filter_upwards [ae_gemMeasure_pos α hα] with v hv n
  rw [hdpBreakLaw, ite_eq_left ⟨mul_pos hβ (hv n).1, mul_pos hβ (hv n).2⟩]

/-- For `α > 0` and `β ≤ 0` the law of the weights is the Dirac mass at the zero sequence: for
GEM(α)-almost every `v` the first parameter `β v_n` of every factor of `hdpBreakKernel β v` is not
positive, so every factor is `δ₀`, every proportion is `0` and so is every weight. -/
theorem hdpWeightMeasure_of_nonpos (α : ℝ) (hα : 0 < α) {β : ℝ} (hβ : β ≤ 0) :
    hdpWeightMeasure α hα β = Measure.dirac 0 := by
  have h : ∀ᵐ v ∂gemMeasure α hα,
      hdpBreakKernel β v = Kernel.const (ℕ → ℝ) (Measure.dirac (0 : ℕ → ℝ)) v := by
    filter_upwards [ae_gemMeasure_pos α hα] with v hv
    have hfac : hdpBreakLaw β v = fun _ ↦ Measure.dirac 0 := by
      funext n
      exact ite_eq_right fun h ↦
        (mul_nonpos_of_nonpos_of_nonneg hβ (hv n).1.le).not_gt h.1
    rw [hdpBreakKernel_apply, Kernel.const_apply, hfac]
    exact Measure.infinitePi_dirac fun _ ↦ (0 : ℝ)
  rw [hdpWeightMeasure, Measure.comp_congr h, Measure.const_comp, measure_univ, one_smul,
    Measure.map_dirac' measurable_stickWeight_seq]
  congr 1
  funext k
  simp [stickWeight]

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
