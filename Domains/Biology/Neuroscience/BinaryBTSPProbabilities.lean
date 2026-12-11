/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Neuroscience.BinaryBTSP
import MathlibExt.Probability.Distributions.PoissonBinomial
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Real

/-!
# Binary stochastic BTSP probabilities

The neuron update rate, independent-synapse estimates and replay law accompany the exact
learning parity and activation probabilities of the shared-gate binary BTSP model.

Y. Wu and W. Maass, “A simple model for Behavioral Time Scale Synaptic Plasticity (BTSP)
provides content addressable memory with binary synapses and one-shot learning”, Nature
Communications 16 (2025), 342, Results Eq. (1), Methods Lemma 1 and Eqs. (2–3), (8–21),
https://doi.org/10.1038/s41467-024-55563-6.
-/

@[expose] public section

namespace WantedExt.Biology.BinaryBTSPWanted

open MeasureTheory ProbabilityTheory
open Domains.Biology.Neuroscience.BinaryBTSP
open scoped unitInterval

/-- The update rate `f_q / 2`: the probability that a plateau of rate `f_q`, followed by an
independent fair update coin, makes the whole neuron update. -/
noncomputable def updateRate (f_q : unitInterval) : unitInterval :=
  ⟨(f_q : ℝ) / 2, by constructor <;> linarith [f_q.2.1, f_q.2.2]⟩

/-- Independent-synapse estimate for a fixed cue gate. For `M ≥ 1` stored items, a cue with `d`
active coordinates and cue gate `b`: the product law on `{0,1}^d` of independent Bernoulli bits of
rate `f_w * θ_b`, where `θ_true = (1 + (1 - f_p f_q)^(M-1))/2` and
`θ_false = (1 - (1 - f_p f_q)^(M-1))/2`. For a present connection these are the exact marginal
probabilities of the shared-gate model's final synapses
(`Domains.Biology.Neuroscience.BinaryBTSP.present_fixed_cue`), and the independent mask gives the
factor `f_w`. -/
noncomputable def independentSynapses (M d : ℕ) (f_p f_q f_w : unitInterval) (b : Bool) :
    Measure (Fin d → Bool) :=
  Measure.pi fun _ => bernoulliMeasure true false
    (f_w * theta b (f_p * updateRate f_q) (M - 1))

/-- The McCulloch–Pitts input count for a binary cue and binary final synapses. -/
noncomputable def inputCount {m : ℕ} (x weights : Fin m → Bool) : ℕ :=
  {i | x i = true ∧ weights i = true}.ncard

/-- Independent-synapse firing estimate for a cue with `d` active coordinates: the probability,
under the independent-synapse law with cue gate `b`, that strictly more than `v_th` of the `d`
synapses are on. -/
noncomputable def firingEstimate (M d : ℕ) (f_p f_q f_w : unitInterval)
    (b : Bool) (v_th : ℝ) : ℝ :=
  (independentSynapses M d f_p f_q f_w b).real
    {weights | v_th < (inputCount (fun _ => true) weights : ℝ)}

/-- The product of an i.i.d. Bernoulli(`f_p`) cue on `m` coordinates, an independent
Bernoulli(`f_q / 2`) gate, and independent synapse vectors with the independent-synapse laws for
gate values true and false. `binary_btsp_probabilities` uses it to state the independence estimate
of the firing probability. -/
noncomputable def independentReplayLaw (M m : ℕ) (f_p f_q f_w : unitInterval) :
    Measure ((Fin m → Bool) × Bool × (Fin m → Bool) × (Fin m → Bool)) :=
  (Measure.pi fun _ : Fin m => bernoulliMeasure true false f_p).prod
    ((bernoulliMeasure true false (updateRate f_q)).prod
      ((independentSynapses M m f_p f_q f_w true).prod
        (independentSynapses M m f_p f_q f_w false)))

private lemma binomial_parity (N : ℕ) (p : unitInterval) :
    (binomial N p).real {k | Even k} = (1 + (1 - 2 * (p : ℝ)) ^ N) / 2 ∧
    (binomial N p).real {k | Odd k} = (1 - (1 - 2 * (p : ℝ)) ^ N) / 2 := by
  classical
  have hc (x : Fin N → Bool) : (List.ofFn x).count true = gateCount x := by
    simp [List.count_ofFn, gateCount, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
  have he (x : Fin N → Bool) :
      stored true true (fun _ => true) x = true ↔ Even (gateCount x) := by
    simp only [stored, Bool.true_and, learn_eq_xor]
    simp only [hc, Nat.even_iff]
    rcases Nat.mod_two_eq_zero_or_one (gateCount x) with h | h <;> simp [h]
  have ho (x : Fin N → Bool) :
      stored false true (fun _ => true) x = true ↔ Odd (gateCount x) := by
    simp [stored, learn_eq_xor, hc, Nat.odd_iff]
  have ht (b : Bool) := stored_fixed_gates b p (fun _ : Fin N => true)
  have hg : gateCount (fun _ : Fin N => true) = N := by simp [gateCount]
  constructor
  · rw [← (gateCount_hasLaw N p).measureReal_eq (p := Even) .of_discrete]
    simpa [← he, hg, theta] using ht true
  · rw [← (gateCount_hasLaw N p).measureReal_eq (p := Odd) .of_discrete]
    simpa [← ho, hg, theta] using ht false

private lemma independent_count (M d : ℕ) (f_p f_q f_w : unitInterval) (b : Bool) :
    HasLaw (inputCount (fun _ : Fin d => true))
      (binomial d (f_w * theta b (f_p * updateRate f_q) (M - 1)))
      (independentSynapses M d f_p f_q f_w b) := by
  have he : inputCount (fun _ : Fin d => true) = @gateCount d := by
    funext weights
    simp [inputCount, gateCount]
  rw [he]
  simpa only [independentSynapses] using
    gateCount_hasLaw d (f_w * theta b (f_p * updateRate f_q) (M - 1))

private lemma independent_tail (M d : ℕ) (f_p f_q f_w : unitInterval) (b : Bool) (v : ℝ) :
    firingEstimate M d f_p f_q f_w b v =
      1 - (binomial d (f_w * theta b (f_p * updateRate f_q) (M - 1))).real
        {k : ℕ | (k : ℝ) ≤ v} := by
  unfold firingEstimate
  rw [(independent_count M d f_p f_q f_w b).measureReal_eq
    (p := fun k : ℕ => v < (k : ℝ)) .of_discrete]
  have he : {k : ℕ | v < (k : ℝ)} = {k : ℕ | (k : ℝ) ≤ v}ᶜ := by
    ext k
    simp
  rw [he, probReal_compl_eq_one_sub .of_discrete]

private lemma cue_count (m : ℕ) (x : Fin m → Bool) (p : unitInterval) :
    HasLaw (inputCount x) (binomial (gateCount x) p)
      (Measure.pi fun _ : Fin m => bernoulliMeasure true false p) := by
  classical
  let A := {i : Fin m | x i = true}
  let e := Fintype.equivFin A
  let μ := bernoulliMeasure true false p
  let restrict := fun w : Fin m → Bool => fun j : Fin (Fintype.card A) => w (e.symm j).val
  have hproject : MeasurePreserving (fun w : Fin m → Bool => fun i : A => w i.val)
      (Measure.pi fun _ : Fin m => μ) (Measure.pi fun _ : A => μ) :=
    measurePreserving_fst.comp (measurePreserving_piEquivPiSubtypeProd (fun _ => μ)
      (fun i => x i = true))
  have hreindex : MeasurePreserving (fun w : A → Bool => fun j => w (e.symm j))
      (Measure.pi fun _ : A => μ) (Measure.pi fun _ : Fin (Fintype.card A) => μ) :=
    (measurePreserving_piCongrLeft (fun _ : A => μ) e.symm).symm _
  have hrestrict : MeasurePreserving restrict (Measure.pi fun _ : Fin m => μ)
      (Measure.pi fun _ : Fin (Fintype.card A) => μ) := hreindex.comp hproject
  have hn : Fintype.card A = gateCount x := by
    simp [A, gateCount, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
  have hc (w : Fin m → Bool) : inputCount x w = gateCount (restrict w) := by
    apply Set.ncard_congr'
    refine { toFun := fun i => ⟨e ⟨i.val, i.property.1⟩, ?_⟩,
             invFun := fun j => ⟨(e.symm j.val).val, (e.symm j.val).property, j.property⟩,
             left_inv := ?_, right_inv := ?_ }
    · simpa [restrict] using i.property.2
    · intro i
      simp
    · intro j
      simp
  have h := (gateCount_hasLaw (Fintype.card A) p).measurePreserving .of_discrete
  have hl : HasLaw (fun w => gateCount (restrict w)) (binomial (Fintype.card A) p)
      (Measure.pi fun _ : Fin m => μ) := (h.comp hrestrict).hasLaw
  simpa only [← hc, hn] using hl

private lemma independent_cue_firing (M m : ℕ) (f_p f_q f_w : unitInterval)
    (x : Fin m → Bool) (b : Bool) (v : ℝ) :
    (independentSynapses M m f_p f_q f_w b).real {w | v < (inputCount x w : ℝ)} =
      firingEstimate M (gateCount x) f_p f_q f_w b v := by
  unfold firingEstimate
  rw [(independent_count M (gateCount x) f_p f_q f_w b).measureReal_eq
    (p := fun k : ℕ => v < (k : ℝ)) .of_discrete]
  exact (cue_count m x (f_w * theta b (f_p * updateRate f_q) (M - 1))).measureReal_eq
    (p := fun k : ℕ => v < (k : ℝ)) .of_discrete

private lemma integrate_gate (M m : ℕ) (f_p f_q f_w : unitInterval) (x : Fin m → Bool) (v : ℝ) :
    (∫ z, {z : Bool × (Fin m → Bool) × (Fin m → Bool) |
      v < (inputCount x (if z.1 then z.2.1 else z.2.2) : ℝ)}.indicator 1 z
      ∂(bernoulliMeasure true false (updateRate f_q)).prod
        ((independentSynapses M m f_p f_q f_w true).prod
          (independentSynapses M m f_p f_q f_w false))) =
    (f_q : ℝ) / 2 * (independentSynapses M m f_p f_q f_w true).real
      {w | v < (inputCount x w : ℝ)} +
    (1 - (f_q : ℝ) / 2) * (independentSynapses M m f_p f_q f_w false).real
      {w | v < (inputCount x w : ℝ)} := by
  let T := independentSynapses M m f_p f_q f_w true
  let O := independentSynapses M m f_p f_q f_w false
  let : IsProbabilityMeasure T := by unfold T independentSynapses; infer_instance
  let : IsProbabilityMeasure O := by unfold O independentSynapses; infer_instance
  rw [integral_prod _ .of_finite, integral_bernoulliMeasure]
  change (f_q : ℝ) / 2 * (∫ z, {z : (Fin m → Bool) × (Fin m → Bool) |
    v < (inputCount x z.1 : ℝ)}.indicator 1 z ∂T.prod O) +
    (1 - (f_q : ℝ) / 2) * (∫ z, {z : (Fin m → Bool) × (Fin m → Bool) |
    v < (inputCount x z.2 : ℝ)}.indicator 1 z ∂T.prod O) = _
  have ht : (∫ z, {z : (Fin m → Bool) × (Fin m → Bool) |
      v < (inputCount x z.1 : ℝ)}.indicator 1 z ∂T.prod O) =
      T.real {w | v < (inputCount x w : ℝ)} := by
    rw [integral_prod _ .of_finite]
    simp only [Set.indicator, Set.mem_ofPred_eq, Pi.one_apply]
    simp_rw [integral_const, probReal_univ, one_smul]
    simpa only [Set.indicator, Set.mem_ofPred_eq, Pi.one_apply] using
      integral_indicator_one (μ := T) (s := {w | v < (inputCount x w : ℝ)}) .of_discrete
  have ho : (∫ z, {z : (Fin m → Bool) × (Fin m → Bool) |
      v < (inputCount x z.2 : ℝ)}.indicator 1 z ∂T.prod O) =
      O.real {w | v < (inputCount x w : ℝ)} := by
    rw [integral_prod _ .of_finite]
    have he (w : Fin m → Bool) :
        (∫ y, {z : (Fin m → Bool) × (Fin m → Bool) |
          v < (inputCount x z.2 : ℝ)}.indicator 1 (w, y) ∂O) =
        O.real {y | v < (inputCount x y : ℝ)} := by
      simpa only [Set.indicator, Set.mem_ofPred_eq, Pi.one_apply] using
        integral_indicator_one (μ := O) (s := {y | v < (inputCount x y : ℝ)}) .of_discrete
    simp_rw [he]
    simp
  rw [ht, ho]

/-- Binary stochastic BTSP with zero initial weights, independent connection masks of rate
`f_w`, iid input bits of rate `f_p`, and independent neuron-level effective gates of rate
`f_q / 2` per presentation. An active input toggles a present synapse whenever the whole neuron
updates, without any postsynaptic-firing argument. Repeated item presentations count separately.
The representative-neuron laws apply to each of any finite number of memory neurons.

For a distinguished stored item, `hM` supplies `M ≥ 1`; `Fin d` indexes its active coordinates.
The parity identities and activation marginals are exact for the shared-gate model. Conditional
activation is asserted only when the cue-gate/present-connection event has positive mass.
The firing and random-cue formulas concern `independentSynapses` and `independentReplayLaw`:
these are estimates obtained by treating synapses as independent, rather than unconditional
firing laws of `sampleLaw`. Real thresholds, empty cues and endpoint rates are included.
The binomial lower event is the CDF at `v_th`, so its complement uses strict firing.

Under `0 < f_p * f_q < 1` the activation probabilities straddle one half, their gap has
geometric ratio `1 - f_p * f_q` and tends to zero, and the independent-synapse firing estimate
is weakly larger for the updated neurons. A strict firing gap is not asserted at degenerate
connectivity or thresholds. Adding an independent fair toggle instead makes parity uniform.

Source: Y. Wu and W. Maass, “A simple model for Behavioral Time Scale Synaptic Plasticity (BTSP)
provides content addressable memory with binary synapses and one-shot learning”, Nature
Communications 16 (2025), 342, Results Eq. (1), Methods Lemma 1 and Eqs. (2–3), (8–21),
https://doi.org/10.1038/s41467-024-55563-6. The page re-derives the estimates for the core rule:
the mixture weights here are `f_q / 2` and `1 - f_q / 2`, whereas the source's Eqs. (16), (17)
and (20) use `f_q` and `1 - f_q` in its different update model. -/
public theorem binary_btsp_probabilities (M : ℕ) (hM : 1 ≤ M)
    (f_p f_q f_w : unitInterval) :
    let q := updateRate f_q
    let p_e := theta true (f_p * q) (M - 1)
    let p_o := theta false (f_p * q) (M - 1)
    ((bernoulliMeasure true false f_q).prod (bernoulliMeasure true false (updateRate 1))).real
      {z | z.1 && z.2 = true} = (f_q : ℝ) / 2 ∧
    (∀ (initial input gate : Bool),
      learn initial [gate && input] = if gate && input then !initial else initial) ∧
    (∀ toggles : List Bool,
      learn false toggles = (toggles.count true % 2 == 1)) ∧
    (∀ (N : ℕ) (p : unitInterval),
      (binomial N p).real {k | Even k} = (1 + (1 - 2 * (p : ℝ)) ^ N) / 2 ∧
      (binomial N p).real {k | Odd k} = (1 - (1 - 2 * (p : ℝ)) ^ N) / 2) ∧
    ((p_e : ℝ) = (1 + (1 - (f_p : ℝ) * f_q) ^ (M - 1)) / 2 ∧
      (p_o : ℝ) = (1 - (1 - (f_p : ℝ) * f_q) ^ (M - 1)) / 2 ∧
      ∀ b : Bool,
        ((Measure.pi fun _ : Fin (M - 1) => bernoulliMeasure true false q).prod
          (Measure.pi fun _ : Fin (M - 1) => bernoulliMeasure true false f_p)).real
          {z | stored b true z.1 z.2 = true} = if b then (p_e : ℝ) else (p_o : ℝ)) ∧
    (∀ (d : ℕ) (i : Fin d) (b : Bool),
      0 < (bernoulliMeasure true false q).real {b} * (f_w : ℝ) →
      (cond (sampleLaw (M - 1) d f_p q f_w) {z | z.1 = b ∧ (z.2.2 i).1 = true}).real
        {z | stored z.1 (z.2.2 i).1 z.2.1 (z.2.2 i).2 = true} =
          if b then (p_e : ℝ) else (p_o : ℝ)) ∧
    (∀ (d : ℕ) (b : Bool) (v_th : ℝ),
      HasLaw (inputCount (fun _ : Fin d => true))
        (binomial d (f_w * (if b then p_e else p_o)))
        (independentSynapses M d f_p f_q f_w b) ∧
      firingEstimate M d f_p f_q f_w b v_th =
        1 - (binomial d (f_w * (if b then p_e else p_o))).real
          {k : ℕ | (k : ℝ) ≤ v_th}) ∧
    (∀ (m : ℕ) (v_th : ℝ),
      (independentReplayLaw M m f_p f_q f_w).real
        {z | v_th < (inputCount z.1 (if z.2.1 then z.2.2.1 else z.2.2.2) : ℝ)} =
      ∑ d ∈ Finset.range (m + 1), (m.choose d : ℝ) * (f_p : ℝ) ^ d *
        (1 - (f_p : ℝ)) ^ (m - d) *
        ((f_q : ℝ) / 2 * firingEstimate M d f_p f_q f_w true v_th +
          (1 - (f_q : ℝ) / 2) * firingEstimate M d f_p f_q f_w false v_th)) ∧
    ((0 < (f_p : ℝ) * f_q ∧ (f_p : ℝ) * f_q < 1) →
      (1 / 2 : ℝ) < p_e ∧ (p_o : ℝ) < 1 / 2 ∧
      (p_e : ℝ) - p_o = (1 - (f_p : ℝ) * f_q) ^ (M - 1) ∧
      (theta true (f_p * q) M : ℝ) - theta false (f_p * q) M =
        (1 - (f_p : ℝ) * f_q) * ((p_e : ℝ) - p_o) ∧
      Filter.Tendsto
        (fun K : ℕ => (theta true (f_p * q) (K - 1) : ℝ) -
          theta false (f_p * q) (K - 1)) Filter.atTop (nhds 0) ∧
      ∀ (d : ℕ) (v_th : ℝ),
        firingEstimate M d f_p f_q f_w false v_th ≤
          firingEstimate M d f_p f_q f_w true v_th) ∧
    (∀ r : unitInterval,
      ((bernoulliMeasure true false r).prod
        (bernoulliMeasure true false (updateRate 1))).real
        {z | z.1 ^^ z.2 = true} = 1 / 2)
    := by
  dsimp only
  have hr : 2 * ((f_p : ℝ) * updateRate f_q) = (f_p : ℝ) * f_q := by
    change 2 * ((f_p : ℝ) * ((f_q : ℝ) / 2)) = _
    ring
  refine ⟨?_, ?_, ?_, binomial_parity, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have he : {z : Bool × Bool | z.1 && z.2 = true} = {true} ×ˢ {true} := by
      ext ⟨a, b⟩
      cases a <;> cases b <;> simp
    rw [he, measureReal_prod_prod]
    simp [updateRate, div_eq_mul_inv]
  · intro initial input gate
    cases initial <;> cases input <;> cases gate <;> rfl
  · intro toggles
    simpa using learn_eq_xor false toggles
  · refine ⟨?_, ?_, ?_⟩
    · change (1 - -1 * (1 - 2 * ((f_p : ℝ) * updateRate f_q)) ^ (M - 1)) / 2 = _
      rw [hr]
      ring
    · change (1 - 1 * (1 - 2 * ((f_p : ℝ) * updateRate f_q)) ^ (M - 1)) / 2 = _
      rw [hr]
      ring
    · intro b
      cases b <;> exact present_fixed_cue (M - 1) _ f_p (updateRate f_q)
  · intro d i b hp
    cases b <;> exact present_conditional_sampleLaw i _ f_p (updateRate f_q) f_w hp
  · intro d b v
    cases b <;> exact ⟨independent_count M d f_p f_q f_w _,
      independent_tail M d f_p f_q f_w _ v⟩
  · intro m v
    let : IsProbabilityMeasure (independentSynapses M m f_p f_q f_w true) := by
      unfold independentSynapses
      infer_instance
    let : IsProbabilityMeasure (independentSynapses M m f_p f_q f_w false) := by
      unfold independentSynapses
      infer_instance
    let F := fun d : ℕ => (f_q : ℝ) / 2 * firingEstimate M d f_p f_q f_w true v +
      (1 - (f_q : ℝ) / 2) * firingEstimate M d f_p f_q f_w false v
    unfold independentReplayLaw
    rw [← integral_indicator_one .of_discrete, integral_prod _ .of_finite]
    have hi (x : Fin m → Bool) :
        (∫ z, {z : (Fin m → Bool) × Bool × (Fin m → Bool) × (Fin m → Bool) |
          v < (inputCount z.1 (if z.2.1 then z.2.2.1 else z.2.2.2) : ℝ)}.indicator 1
          (x, z) ∂(bernoulliMeasure true false (updateRate f_q)).prod
            ((independentSynapses M m f_p f_q f_w true).prod
              (independentSynapses M m f_p f_q f_w false))) = F (gateCount x) := by
      simpa only [independent_cue_firing, Set.indicator, Set.mem_ofPred_eq, Pi.one_apply] using
        integrate_gate M m f_p f_q f_w x v
    simp_rw [hi]
    change (∫ x, F (gateCount x) ∂Measure.pi fun _ : Fin m =>
      bernoulliMeasure true false f_p) = _
    calc
      _ = ∫ d, F d ∂binomial m f_p :=
        (gateCount_hasLaw m f_p).integral_comp (f := F)
          Measurable.of_discrete.aestronglyMeasurable
      _ = _ := by
        have he : Finset.Iic m = Finset.range (m + 1) := by ext d; simp
        simp only [integral_binomial, smul_eq_mul, he, F]
  · rintro ⟨h₀, h₁⟩
    have hs := parity_straddles_half f_p (updateRate f_q) (M - 1) (hr.symm ▸ h₁)
    refine ⟨hs.1, hs.2, ?_, ?_, ?_, ?_⟩
    · simpa only [hr] using gate_gap (M - 1) f_p (updateRate f_q)
    · rw [gate_gap, gate_gap, hr, ← pow_succ']
      congr 1
      omega
    · apply (gate_gap_tendsto f_p (updateRate f_q) (hr.symm ▸ h₀) (hr.symm ▸ h₁)).comp
      exact Filter.tendsto_atTop.2 fun n =>
        Filter.eventually_atTop.2 ⟨n + 1, fun k hk => by omega⟩
    · intro d v
      unfold firingEstimate
      rw [(independent_count M d f_p f_q f_w false).measureReal_eq
          (p := fun k : ℕ => v < (k : ℝ)) .of_discrete,
        (independent_count M d f_p f_q f_w true).measureReal_eq
          (p := fun k : ℕ => v < (k : ℝ)) .of_discrete]
      by_cases hv : 0 ≤ v
      · have he : {k : ℕ | v < (k : ℝ)} = Set.Ici (⌊v⌋₊ + 1) := by
          ext k
          simp [Nat.floor_lt hv]
        rw [he]
        apply binomial_real_Ici_mono
        change (f_w : ℝ) * _ ≤ (f_w : ℝ) * _
        exact mul_le_mul_of_nonneg_left (hs.2.le.trans hs.1.le) f_w.2.1
      · have he : {k : ℕ | v < (k : ℝ)} = Set.univ := by
          ext k
          simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
          exact (lt_of_not_ge hv).trans_le (Nat.cast_nonneg k)
        simp [he]
  · have he : {z : Bool × Bool | z.1 ^^ z.2 = true} =
        ({true} ×ˢ {false}) ∪ ({false} ×ˢ {true}) := by
      ext ⟨a, b⟩
      cases a <;> cases b <;> simp
    intro r
    rw [he, measureReal_union (by simp) .of_discrete,
      measureReal_prod_prod, measureReal_prod_prod]
    simp [updateRate]
    ring

end WantedExt.Biology.BinaryBTSPWanted
