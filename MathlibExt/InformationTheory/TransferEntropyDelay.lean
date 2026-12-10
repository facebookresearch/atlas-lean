/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import MathlibExt.InformationTheory.MeasureConditionalMutualInformation
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import Mathlib.Probability.Kernel.Composition.Lemmas


/-!
# Interaction delays from self-prediction-optimal transfer entropy

`WantedExt.Biology.TransferEntropyDelayWanted.delayState` collects a finite history.
`WantedExt.Biology.TransferEntropyDelayWanted.OwnFutureSufficient` expresses sufficiency
of that history for future prediction.
`WantedExt.Biology.TransferEntropyDelayWanted.transferEntropySPO` measures conditional
information from a source history to the target sample, given the target history.

## Main results

* `WantedExt.Biology.TransferEntropyDelayWanted.transferEntropySPO_maximal_at_interactionDelay`:
  the single-delay conditional independence assumption implies maximality at the interaction
  delay for jointly stationary processes with sufficient delay states. A unique positive-lag
  maximizer therefore equals the interaction delay.

## References

M. Wibral et al., "Measuring information-transfer delays", PLoS ONE 8(2) (2013), e55809,
Theorem 1 and Methods, Eqs. (6)–(12), https://doi.org/10.1371/journal.pone.0055809;
T. Schreiber, "Measuring information transfer", Physical Review Letters 85 (2000), 461–464,
https://doi.org/10.1103/PhysRevLett.85.461.
-/

@[expose] public section

namespace WantedExt.Biology.TransferEntropyDelayWanted

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

/-- The delay state `(Z t, Z (t - 1), …, Z (t - d + 1))`. -/
def delayState {Ω α : Type*} (Z : ℤ → Ω → α) (d : ℕ) (t : ℤ)
    (ω : Ω) : Fin d → α :=
  fun i ↦ Z (t - (i.val : ℤ)) ω

/-- Every finite block of the process's future is conditionally independent of every finite
block of its own past given its current delay state. -/
def OwnFutureSufficient
    {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [StandardBorelSpace α]
    (μ : ProbabilityMeasure Ω) (Z : ℤ → Ω → α) (d : ℕ) : Prop :=
  ∀ (t : ℤ) (n m : ℕ),
    InformationTheory.conditionalMutualInformation (μ.map (fun ω ↦ (delayState Z d t ω,
      ((fun (i : Fin m) ↦ Z (t + 1 + (i.val : ℤ)) ω), delayState Z n (t - 1) ω)))).toMeasure = 0

/-- Self-prediction-optimal transfer entropy `I(Y t; X-state (t - u) | Y-state (t - 1))`.
The target conditioning state is at lag one for every source lag. -/
noncomputable def transferEntropySPO
    {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [StandardBorelSpace α]
    [MeasurableSpace β] [StandardBorelSpace β]
    (μ : ProbabilityMeasure Ω) (X : ℤ → Ω → α) (Y : ℤ → Ω → β)
    (dx dy : ℕ) (t : ℤ) (u : ℕ) : ℝ≥0∞ :=
  InformationTheory.conditionalMutualInformation (μ.map (fun ω ↦ (delayState Y dy (t - 1) ω,
    (Y t ω, delayState X dx (t - (u : ℤ)) ω)))).toMeasure

private theorem snd_compProd_product {Z S A B : Type*}
    [MeasurableSpace Z] [MeasurableSpace S] [MeasurableSpace A] [MeasurableSpace B]
    (κ : Kernel Z S) (η : Kernel Z A) (ζ : Kernel (Z × S) B)
    [IsMarkovKernel κ] [IsMarkovKernel η] [IsMarkovKernel ζ] :
    (κ ⊗ₖ (η.prodMkRight S ×ₖ ζ)).snd = η ×ₖ (κ ⊗ₖ ζ).snd := by
  ext z : 1
  apply Measure.ext_prod
  intro s t hs ht
  rw [Kernel.snd_apply, Measure.map_apply measurable_snd (hs.prod ht),
    Kernel.compProd_apply (measurable_snd (hs.prod ht)), Kernel.prod_apply_prod]
  change (∫⁻ b, ((η.prodMkRight S ×ₖ ζ) (z, b)) (s ×ˢ t) ∂κ z) = _
  simp_rw [Kernel.prod_apply_prod, Kernel.prodMkRight_apply]
  rw [lintegral_const_mul _ (show Measurable (fun b : S ↦ ζ (z, b) t) from
    (Kernel.measurable_coe ζ ht).comp (measurable_const.prodMk measurable_id)), Kernel.snd_apply,
    Measure.map_apply measurable_snd ht, Kernel.compProd_apply (measurable_snd ht)]
  rfl

private theorem compProd_independent {Z S A : Type*}
    [MeasurableSpace Z] [MeasurableSpace S] [MeasurableSpace A]
    (κ : Kernel Z S) (η : Kernel Z A) [IsMarkovKernel κ] [IsMarkovKernel η] :
    κ ⊗ₖ η.prodMkRight S = κ ×ₖ η := by
  ext z s hs
  rw [Kernel.compProd_apply hs, Kernel.prod_apply' _ _ _ hs]
  rfl

private theorem reorder_compProd {Z S A : Type*}
    [MeasurableSpace Z] [MeasurableSpace S] [MeasurableSpace A]
    [StandardBorelSpace S] [Nonempty S]
    (ρ : Measure (Z × S)) [IsFiniteMeasure ρ]
    (κ : Kernel (Z × S) A) [IsMarkovKernel κ] :
    (ρ ⊗ₘ κ).map (fun p ↦ (p.1.1, (p.2, p.1.2))) =
      ρ.fst ⊗ₘ ((ρ.condKernel ⊗ₖ κ).map Prod.swap) := by
  rw [Measure.compProd_map measurable_swap, ← Measure.compProd_assoc',
    ρ.disintegrate ρ.condKernel, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

private theorem drop_compProd {Z S A : Type*}
    [MeasurableSpace Z] [MeasurableSpace S] [MeasurableSpace A]
    [StandardBorelSpace S] [Nonempty S]
    (ρ : Measure (Z × S)) [IsFiniteMeasure ρ]
    (κ : Kernel (Z × S) A) [IsMarkovKernel κ] :
    (ρ ⊗ₘ κ).map (fun p ↦ (p.1.1, p.2)) =
      ρ.fst ⊗ₘ (ρ.condKernel ⊗ₖ κ).snd := by
  rw [Kernel.snd_eq, Measure.compProd_map measurable_snd, ← Measure.compProd_assoc',
    ρ.disintegrate ρ.condKernel, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

private theorem fst_snd_compProd_product {Z S A B : Type*}
    [MeasurableSpace Z] [MeasurableSpace S] [MeasurableSpace A] [MeasurableSpace B]
    (θ : Kernel Z S) (κ : Kernel (Z × S) A) (η : Kernel (Z × S) B)
    [IsMarkovKernel θ] [IsMarkovKernel κ] [IsMarkovKernel η] :
    (θ ⊗ₖ (κ ×ₖ η)).snd.fst = (θ ⊗ₖ κ).snd := by
  ext z s hs
  rw [Kernel.fst_apply, Kernel.snd_apply,
    Measure.map_map measurable_fst measurable_snd,
    Measure.map_apply (by fun_prop) hs,
    Kernel.compProd_apply (measurable_fst.comp measurable_snd hs),
    Kernel.snd_apply, Measure.map_apply measurable_snd hs,
    Kernel.compProd_apply (measurable_snd hs)]
  apply lintegral_congr
  intro b
  change ((κ ×ₖ η) (z, b)) (Prod.fst ⁻¹' s) = κ (z, b) s
  rw [← Measure.map_apply measurable_fst hs, ← Kernel.fst_apply, Kernel.fst_prod]

private theorem snd_snd_compProd_product {Z S A B : Type*}
    [MeasurableSpace Z] [MeasurableSpace S] [MeasurableSpace A] [MeasurableSpace B]
    (θ : Kernel Z S) (κ : Kernel (Z × S) A) (η : Kernel (Z × S) B)
    [IsMarkovKernel θ] [IsMarkovKernel κ] [IsMarkovKernel η] :
    (θ ⊗ₖ (κ ×ₖ η)).snd.snd = (θ ⊗ₖ η).snd := by
  ext z s hs
  rw [Kernel.snd_apply, Kernel.snd_apply,
    Measure.map_map measurable_snd measurable_snd,
    Measure.map_apply (by fun_prop) hs,
    Kernel.compProd_apply (measurable_snd.comp measurable_snd hs),
    Kernel.snd_apply, Measure.map_apply measurable_snd hs,
    Kernel.compProd_apply (measurable_snd hs)]
  apply lintegral_congr
  intro b
  change ((κ ×ₖ η) (z, b)) (Prod.snd ⁻¹' s) = η (z, b) s
  rw [← Measure.map_apply measurable_snd hs, ← Kernel.snd_apply, Kernel.snd_prod]

private theorem information_reorder {Z S A : Type*}
    [MeasurableSpace Z] [MeasurableSpace S] [MeasurableSpace A]
    [StandardBorelSpace S] [StandardBorelSpace A] [Nonempty S] [Nonempty A]
    (ρ : Measure (Z × S)) [IsFiniteMeasure ρ]
    (κ : Kernel (Z × S) A) [IsMarkovKernel κ] :
    InformationTheory.conditionalMutualInformation
      ((ρ ⊗ₘ κ).map (fun p ↦ (p.1.1, (p.2, p.1.2)))) =
      InformationTheory.klDiv
        ((ρ ⊗ₘ κ).map (fun p ↦ (p.1.1, (p.2, p.1.2))))
        (ρ.fst ⊗ₘ ((ρ.condKernel ⊗ₖ κ).snd ×ₖ ρ.condKernel)) := by
  let Q := (ρ ⊗ₘ κ).map (fun p ↦ (p.1.1, (p.2, p.1.2)))
  have hQ : Q = ρ.fst ⊗ₘ ((ρ.condKernel ⊗ₖ κ).map Prod.swap) :=
    reorder_compProd ρ κ
  let := Kernel.IsMarkovKernel.map (ρ.condKernel ⊗ₖ κ) measurable_swap
  have hfst : Q.fst = ρ.fst := by rw [hQ, Measure.fst_compProd]
  rw [InformationTheory.conditionalMutualInformation_eq_klDiv_of_disintegration Q
    ((ρ.condKernel ⊗ₖ κ).map Prod.swap) (by rw [hfst]; exact hQ), hfst]
  simp only [← Kernel.swapRight_eq, Kernel.fst_swapRight, Kernel.snd_swapRight,
    Kernel.fst_compProd]
  rfl

private theorem information_drop_product {Z S A B : Type*}
    [MeasurableSpace Z] [MeasurableSpace S] [MeasurableSpace A] [MeasurableSpace B]
    [StandardBorelSpace S] [StandardBorelSpace A] [StandardBorelSpace B]
    [Nonempty S] [Nonempty A] [Nonempty B]
    (ρ : Measure (Z × S)) [IsFiniteMeasure ρ]
    (κ : Kernel (Z × S) A) (η : Kernel (Z × S) B)
    [IsMarkovKernel κ] [IsMarkovKernel η] :
    InformationTheory.conditionalMutualInformation
      ((ρ ⊗ₘ (κ ×ₖ η)).map (fun p ↦ (p.1.1, p.2))) =
      InformationTheory.klDiv
        ((ρ ⊗ₘ (κ ×ₖ η)).map (fun p ↦ (p.1.1, p.2)))
        (ρ.fst ⊗ₘ ((ρ.condKernel ⊗ₖ κ).snd ×ₖ (ρ.condKernel ⊗ₖ η).snd)) := by
  let Q := (ρ ⊗ₘ (κ ×ₖ η)).map (fun p ↦ (p.1.1, p.2))
  have hQ : Q = ρ.fst ⊗ₘ (ρ.condKernel ⊗ₖ (κ ×ₖ η)).snd :=
    drop_compProd ρ (κ ×ₖ η)
  have hfst : Q.fst = ρ.fst := by rw [hQ, Measure.fst_compProd]
  rw [InformationTheory.conditionalMutualInformation_eq_klDiv_of_disintegration Q
    (ρ.condKernel ⊗ₖ (κ ×ₖ η)).snd (by rw [hfst]; exact hQ), hfst,
    fst_snd_compProd_product, snd_snd_compProd_product]

private theorem append_product {E A B : Type*}
    [MeasurableSpace E] [MeasurableSpace A] [MeasurableSpace B]
    (ρ : Measure E) [IsFiniteMeasure ρ]
    (κ : Kernel E A) (η : Kernel E B) [IsMarkovKernel κ] [IsMarkovKernel η] :
    ((ρ ⊗ₘ κ) ⊗ₘ η.prodMkRight A).map MeasurableEquiv.prodAssoc =
      ρ ⊗ₘ (κ ×ₖ η) := by
  rw [Measure.compProd_assoc', compProd_independent]

private theorem fork_bound {Z S A B : Type*}
    [MeasurableSpace Z] [MeasurableSpace S] [MeasurableSpace A] [MeasurableSpace B]
    [StandardBorelSpace S] [StandardBorelSpace A] [StandardBorelSpace B]
    [Nonempty S] [Nonempty A] [Nonempty B]
    (ρ : Measure (Z × S)) [IsFiniteMeasure ρ]
    (κ : Kernel (Z × S) A) (η : Kernel (Z × S) B)
    [IsMarkovKernel κ] [IsMarkovKernel η] :
    InformationTheory.conditionalMutualInformation
      ((ρ ⊗ₘ (κ ×ₖ η)).map (fun p ↦ (p.1.1, p.2))) ≤
    InformationTheory.conditionalMutualInformation
      ((ρ ⊗ₘ κ).map (fun p ↦ (p.1.1, (p.2, p.1.2)))) := by
  let a := (ρ.condKernel ⊗ₖ κ).snd
  let P := ρ ⊗ₘ κ
  let R := ρ ⊗ₘ a.prodMkRight S
  let k := η.prodMkRight A
  let f : ((Z × S) × A) × B → Z × (A × B) :=
    fun p ↦ (p.1.1.1, (p.1.2, p.2))
  have hP : (P ⊗ₘ k).map f =
      (ρ ⊗ₘ (κ ×ₖ η)).map (fun p ↦ (p.1.1, p.2)) := by
    rw [← append_product ρ κ η, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have hR : (R ⊗ₘ k).map f =
      ρ.fst ⊗ₘ (a ×ₖ (ρ.condKernel ⊗ₖ η).snd) := by
    calc (R ⊗ₘ k).map f
      _ = ((R ⊗ₘ k).map MeasurableEquiv.prodAssoc).map (fun p ↦ (p.1.1, p.2)) := by
        rw [Measure.map_map (by fun_prop) (by fun_prop)]
        rfl
      _ = (ρ ⊗ₘ (a.prodMkRight S ×ₖ η)).map (fun p ↦ (p.1.1, p.2)) := by
        rw [append_product]
      _ = _ := by rw [drop_compProd, snd_compProd_product]
  have hR' : R.map (fun p ↦ (p.1.1, (p.2, p.1.2))) =
      ρ.fst ⊗ₘ (a ×ₖ ρ.condKernel) := by
    rw [reorder_compProd, compProd_independent, Kernel.map_prod_swap]
  rw [information_drop_product]
  calc InformationTheory.klDiv _ _
    _ = InformationTheory.klDiv ((P ⊗ₘ k).map f) ((R ⊗ₘ k).map f) := by rw [hP, hR]
    _ ≤ InformationTheory.klDiv (P ⊗ₘ k) (R ⊗ₘ k) :=
      InformationTheory.klDiv_map_le _ _ (by fun_prop)
    _ = InformationTheory.klDiv P R := InformationTheory.klDiv_compProd_left P R k
    _ ≤ InformationTheory.klDiv
        (P.map (fun p ↦ (p.1.1, (p.2, p.1.2))))
        (R.map (fun p ↦ (p.1.1, (p.2, p.1.2)))) := by
      have h := InformationTheory.klDiv_map_le
        (P.map (fun p ↦ (p.1.1, (p.2, p.1.2))))
        (R.map (fun p ↦ (p.1.1, (p.2, p.1.2))))
        (g := fun p ↦ ((p.1, p.2.2), p.2.1)) (by fun_prop)
      have hm : Measurable (fun p : (Z × S) × A ↦ (p.1.1, (p.2, p.1.2))) := by fun_prop
      have hg : Measurable (fun p : Z × (A × S) ↦ ((p.1, p.2.2), p.2.1)) := by fun_prop
      simpa only [Measure.map_map hg hm,
        Function.comp_def, Prod.mk.eta, Measure.map_id'] using h
    _ = _ := by rw [information_reorder, hR']

private theorem conditional_bound {Z S A B : Type*}
    [MeasurableSpace Z] [MeasurableSpace S] [MeasurableSpace A] [MeasurableSpace B]
    [StandardBorelSpace S] [StandardBorelSpace A] [StandardBorelSpace B]
    [Nonempty S] [Nonempty A] [Nonempty B]
    (Q : Measure ((Z × S) × (A × B))) [IsFiniteMeasure Q]
    (hQ : InformationTheory.conditionalMutualInformation Q = 0) :
    InformationTheory.conditionalMutualInformation (Q.map (fun p ↦ (p.1.1, p.2))) ≤
    InformationTheory.conditionalMutualInformation
      (Q.map (fun p ↦ (p.1.1, (p.2.1, p.1.2)))) := by
  have hfactor : Q = Q.fst ⊗ₘ (Q.condKernel.fst ×ₖ Q.condKernel.snd) :=
    InformationTheory.klDiv_eq_zero_iff.mp
      ((InformationTheory.conditionalMutualInformation_eq_klDiv Q).symm.trans hQ)
  have hA : Q.map (fun p ↦ (p.1.1, (p.2.1, p.1.2))) =
      (Q.fst ⊗ₘ Q.condKernel.fst).map (fun p ↦ (p.1.1, (p.2, p.1.2))) := by
    calc Q.map (fun p ↦ (p.1.1, (p.2.1, p.1.2)))
      _ = ((Q.fst ⊗ₘ (Q.condKernel.fst ×ₖ Q.condKernel.snd)).map
          (Prod.map id Prod.fst)).map (fun p ↦ (p.1.1, (p.2, p.1.2))) := by
        rw [Measure.map_map (by fun_prop) (by fun_prop), ← hfactor]
        rfl
      _ = _ := by
        rw [← Measure.compProd_map measurable_fst, ← Kernel.fst_eq, Kernel.fst_prod]
  simpa only [← hA, ← hfactor] using fork_bound Q.fst Q.condKernel.fst Q.condKernel.snd

private theorem map_compProd_swap {Z S A : Type*}
    [MeasurableSpace Z] [MeasurableSpace S] [MeasurableSpace A]
    (ρ : Measure (S × Z)) [IsFiniteMeasure ρ]
    (κ : Kernel (S × Z) A) [IsMarkovKernel κ] :
    (ρ ⊗ₘ κ).map (Prod.map Prod.swap id) =
      (ρ.map Prod.swap) ⊗ₘ (κ.comap Prod.swap measurable_swap) := by
  apply Measure.ext_prod
  intro s t hs ht
  rw [Measure.map_apply (measurable_swap.prodMap measurable_id) (hs.prod ht)]
  change (ρ ⊗ₘ κ) ((Prod.swap ⁻¹' s) ×ˢ t) = _
  rw [Measure.compProd_apply_prod (measurable_swap hs) ht,
    Measure.compProd_apply_prod hs ht,
    setLIntegral_map hs ((κ.comap Prod.swap measurable_swap).measurable_coe ht) measurable_swap]
  simp only [Kernel.comap_apply, Prod.swap_swap]

private theorem conditional_zero_swap {Z S A B : Type*}
    [MeasurableSpace Z] [MeasurableSpace S] [MeasurableSpace A] [MeasurableSpace B]
    [StandardBorelSpace A] [StandardBorelSpace B] [Nonempty A] [Nonempty B]
    (Q : Measure ((S × Z) × (A × B))) [IsFiniteMeasure Q]
    (hQ : InformationTheory.conditionalMutualInformation Q = 0) :
    InformationTheory.conditionalMutualInformation
      (Q.map (Prod.map Prod.swap id)) = 0 := by
  have hfactor : Q = Q.fst ⊗ₘ (Q.condKernel.fst ×ₖ Q.condKernel.snd) :=
    InformationTheory.klDiv_eq_zero_iff.mp
      ((InformationTheory.conditionalMutualInformation_eq_klDiv Q).symm.trans hQ)
  let Q' := Q.map (Prod.map Prod.swap id)
  let κ := Q.condKernel.fst.comap Prod.swap measurable_swap
  let η := Q.condKernel.snd.comap Prod.swap measurable_swap
  have hf : Q' = (Q.fst.map Prod.swap) ⊗ₘ (κ ×ₖ η) := by
    change Q.map (Prod.map Prod.swap id) = _
    conv_lhs => rw [hfactor]
    rw [map_compProd_swap, Kernel.comap_prod]
  have hfst : Q'.fst = Q.fst.map Prod.swap := by rw [hf, Measure.fst_compProd]
  rw [InformationTheory.conditionalMutualInformation_eq_klDiv_of_disintegration Q'
    (κ ×ₖ η) (by rw [hfst]; exact hf), Kernel.fst_prod, Kernel.snd_prod]
  exact InformationTheory.klDiv_eq_zero_iff.mpr (by rw [hfst]; exact hf)

/-- For jointly stationary processes with sufficient delay states and a single positive
interaction delay `δ`, self-prediction-optimal transfer entropy is largest at `δ` among positive
integer source lags. Thus `δ` is a maximizer, and a unique maximizer recovers `δ`.

Observation spaces are standard Borel, including real-valued observations; state dimensions
are finite but observation alphabets need not be finite. Conditional mutual information uses
regular conditional laws and KL divergence in nats, allowing infinite values. All joint laws
come from the same probability space.

The single-delay hypothesis states that, given the source state at `t - δ` and the target state
at `t - 1`, the target sample is conditionally independent of every finite selection of source
samples strictly before `t`. No independence or absence of coupling from `Y` back to `X` is
assumed.

Wibral et al. state Theorem 1 for two coupled systems with a single interaction delay `δ` in their
causal graph: the self-prediction-optimal transfer entropy is maximal when the delay parameter `u`
equals `δ`. Their proof derives this from a d-separation in that graph; the statement here assumes
the corresponding conditional independence instead of the causal graph.

Sources: M. Wibral et al., "Measuring information-transfer delays", PLoS ONE 8(2) (2013), e55809,
Theorem 1 and Methods, Eqs. (6)–(12), https://doi.org/10.1371/journal.pone.0055809;
T. Schreiber, "Measuring information transfer", Physical Review Letters 85 (2000), 461–464,
https://doi.org/10.1103/PhysRevLett.85.461. -/
public theorem transferEntropySPO_maximal_at_interactionDelay
    {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [StandardBorelSpace α]
    [MeasurableSpace β] [StandardBorelSpace β]
    (μ : ProbabilityMeasure Ω) (X : ℤ → Ω → α) (Y : ℤ → Ω → β)
    (hX : ∀ t, Measurable (X t)) (hY : ∀ t, Measurable (Y t))
    (dx dy δ : ℕ) (hdx : 0 < dx) (hdy : 0 < dy) (hδ : 0 < δ)
    (hstationary : ∀ (n : ℕ) (s : Fin n → ℤ) (r : ℤ),
      μ.map (fun ω (i : Fin n) ↦ (X (s i + r) ω, Y (s i + r) ω)) =
        μ.map (fun ω (i : Fin n) ↦ (X (s i) ω, Y (s i) ω)))
    (hXstate : OwnFutureSufficient μ X dx)
    (hYstate : OwnFutureSufficient μ Y dy)
    (hsingleDelay : ∀ (t : ℤ) (n : ℕ) (s : Fin n → ℤ), (∀ i, s i < t) →
      InformationTheory.conditionalMutualInformation (μ.map (fun ω ↦
        ((delayState X dx (t - (δ : ℤ)) ω, delayState Y dy (t - 1) ω),
          (Y t ω, fun (i : Fin n) ↦ X (s i) ω)))).toMeasure = 0) :
    ∀ t : ℤ,
      (∀ u : ℕ, 0 < u →
        transferEntropySPO μ X Y dx dy t u ≤ transferEntropySPO μ X Y dx dy t δ) ∧
      (δ ∈ {u : ℕ | 0 < u ∧ IsMaxOn (transferEntropySPO μ X Y dx dy t)
        {v : ℕ | 0 < v} u}) ∧
      ((∃! u : ℕ, 0 < u ∧ IsMaxOn (transferEntropySPO μ X Y dx dy t)
        {v : ℕ | 0 < v} u) →
        ∀ u : ℕ, 0 < u → IsMaxOn (transferEntropySPO μ X Y dx dy t)
          {v : ℕ | 0 < v} u → u = δ)
    := by
  have _ := hdx
  have _ := hdy
  have _ := hstationary
  have _ := hXstate
  have _ := hYstate
  classical
  let := μ.nonempty
  let := (μ.nonempty.map (X 0))
  let := (μ.nonempty.map (Y 0))
  intro t
  have hmax : ∀ u : ℕ, 0 < u →
      transferEntropySPO μ X Y dx dy t u ≤ transferEntropySPO μ X Y dx dy t δ := by
    intro u hu
    have hbefore : ∀ i : Fin dx, t - (u : ℤ) - (i.val : ℤ) < t := by
      intro i
      have hupos : (0 : ℤ) < u := by exact_mod_cast hu
      have hipos : (0 : ℤ) ≤ i.val := by exact_mod_cast Nat.zero_le i.val
      omega
    have hzero := hsingleDelay t dx (fun i ↦ t - (u : ℤ) - (i.val : ℤ)) hbefore
    let Q := (μ.map (fun ω ↦
      ((delayState X dx (t - (δ : ℤ)) ω, delayState Y dy (t - 1) ω),
        (Y t ω, delayState X dx (t - (u : ℤ)) ω)))).toMeasure
    have hQ : InformationTheory.conditionalMutualInformation Q = 0 := hzero
    have hswap := conditional_zero_swap Q hQ
    have hbound := conditional_bound (Q.map (Prod.map Prod.swap id)) hswap
    have hm : Measurable (fun ω ↦
        ((delayState X dx (t - (δ : ℤ)) ω, delayState Y dy (t - 1) ω),
          (Y t ω, delayState X dx (t - (u : ℤ)) ω))) := by
      apply Measurable.prodMk
      · exact (measurable_pi_iff.mpr fun i ↦ hX _).prodMk
          (measurable_pi_iff.mpr fun i ↦ hY _)
      · exact (hY t).prodMk (measurable_pi_iff.mpr fun i ↦ hX _)
    have hfirst : Measurable (fun p :
        ((Fin dy → β) × (Fin dx → α)) × (β × (Fin dx → α)) ↦ (p.1.1, p.2)) := by
      fun_prop
    have hsecond : Measurable (fun p :
        ((Fin dy → β) × (Fin dx → α)) × (β × (Fin dx → α)) ↦
          (p.1.1, (p.2.1, p.1.2))) := by fun_prop
    simp only [Q, ProbabilityMeasure.toMeasure_map,
      Measure.map_map hfirst (measurable_swap.prodMap measurable_id),
      Measure.map_map hsecond (measurable_swap.prodMap measurable_id)] at hbound
    have hmfirst : Measurable (fun p :
        ((Fin dx → α) × (Fin dy → β)) × (β × (Fin dx → α)) ↦
          ((Prod.map Prod.swap id p).1.1, (Prod.map Prod.swap id p).2)) := by fun_prop
    have hmsecond : Measurable (fun p :
        ((Fin dx → α) × (Fin dy → β)) × (β × (Fin dx → α)) ↦
          ((Prod.map Prod.swap id p).1.1,
            ((Prod.map Prod.swap id p).2.1, (Prod.map Prod.swap id p).1.2))) := by fun_prop
    simp only [Function.comp_def] at hbound
    simpa only [transferEntropySPO, ProbabilityMeasure.toMeasure_map,
      Measure.map_map hmfirst hm, Measure.map_map hmsecond hm, Prod.map_apply,
      Prod.swap_prod_mk, id_eq, Function.comp_def] using hbound
  have hδmax : IsMaxOn (transferEntropySPO μ X Y dx dy t) {v : ℕ | 0 < v} δ := hmax
  refine ⟨hmax, ⟨hδ, hδmax⟩, ?_⟩
  rintro ⟨v, hv, hvunique⟩ u hu humax
  exact (hvunique u ⟨hu, humax⟩).trans (hvunique δ ⟨hδ, hδmax⟩).symm

end WantedExt.Biology.TransferEntropyDelayWanted
