/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Distributions.BinomialEventCount
public import Mathlib.Probability.ConditionalProbability
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Binary behavioral time scale synaptic plasticity

Consider one memory neuron, initially zero weights, and one distinguished stored **item index**
with a fixed cue of `d` active coordinates. Other items may repeat the cue. Independently draw a
Bernoulli connection mask of rate `w` per coordinate, input bits of rate `p` per other item and
coordinate, and one effective gate of rate `q` **shared across coordinates** per item. All three
rates lie in `[0,1]`. In the source's core rule `q` is the plateau probability: removing the
update coin halves the Eq. (1) plateau probability `f_q` to `q = f_q/2`. Given the cue gate and
the number of other open gates, the replay count is binomial on events of positive mass. Before the
count of gates is observed, firing at a strict threshold requires a mixture of tails.

Wu and Maass, *A simple model for Behavioral Time Scale Synaptic Plasticity (BTSP) provides
content addressable memory with binary synapses and one-shot learning*, Nature Communications 16,
342 (2025), Results, Eq. (1) and its core variant; Methods, Lemma 1 and Eqs. (8)–(16).
<https://doi.org/10.1038/s41467-024-55563-6>. The mixture is a consequence for the shared-gate
variant, not the paper's independence estimate or its per-synapse fair-coin model.
-/

public section

namespace Domains.Biology.Neuroscience.BinaryBTSP

open MeasureTheory ProbabilityTheory
open scoped unitInterval

/-- Apply the actual toggles in presentation order: an open toggle reverses the stored bit. -/
@[expose] def learn (initial : Bool) (toggles : List Bool) : Bool :=
  toggles.foldl (fun bit toggle => if toggle then !bit else bit) initial

/-- After any sequence of binary updates, the final bit is the initial bit XOR the parity
of the actual toggles. In particular this counts flips, not distinct patterns. -/
theorem learn_eq_xor (initial : Bool) (toggles : List Bool) :
    learn initial toggles = (initial ^^ (toggles.count true % 2 == 1)) := by
  induction toggles generalizing initial with
  | nil => cases initial <;> rfl
  | cons a t ih =>
    change learn (if a then !initial else initial) t = _
    rw [ih]
    rcases Nat.mod_two_eq_zero_or_one (t.count true) with h | h <;>
      cases a <;> cases initial <;> simp [Nat.add_mod, h]

/-- Starting from zero, a present cue coordinate receives the cue toggle `b` and then the
other indexed items' input bits masked by their common neuron gates. Absent connections stay off. -/
@[expose] def stored {n : ℕ} (b mask : Bool) (gate bits : Fin n → Bool) : Bool :=
  mask && learn b (List.ofFn fun j => gate j && bits j)

private def sign (x : Bool) : ℝ := if x then -1 else 1

private lemma sign_learn (b : Bool) (ts : List Bool) :
    sign (learn b ts) = sign b * (ts.map sign).prod := by
  induction ts generalizing b with
  | nil => simp [learn]
  | cons t ts ih =>
    change sign (learn (if t then !b else b) ts) = _
    rw [ih]
    cases t <;> cases b <;> simp [sign]

/-- Parity parameter after `k` independent bit trials of rate `p ∈ [0,1]` and a fixed cue
bit `b`: the even class for `true`, odd for `false`. -/
@[expose] noncomputable def theta (b : Bool) (p : I) (k : ℕ) : I :=
  ⟨(1 - (if b then (-1 : ℝ) else 1) * (1 - 2 * (p : ℝ)) ^ k) / 2, by
    have h : |1 - 2 * (p : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith [p.2.2], by linarith [p.2.1]⟩
    have hb := abs_le.mp (show |(1 - 2 * (p : ℝ)) ^ k| ≤ 1 by
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) h)
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul] <;>
      constructor <;> linarith⟩

/-- Number of open effective gates among the `n` other indexed presentations at this neuron. -/
@[expose] noncomputable def gateCount {n : ℕ} (g : Fin n → Bool) := {j | g j = true}.ncard

private lemma gate_power {n : ℕ} (g : Fin n → Bool) (r : ℝ) :
    (∏ j, if g j then r else 1) = r ^ gateCount g := by
  classical
  simp [Finset.prod_ite, gateCount, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]

private noncomputable abbrev coin (p : I) := bernoulliMeasure true false p

private lemma mass_of_sign {Ω : Type*} [MeasurableSpace Ω] [Finite Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → Bool) :
    μ.real {x | X x = true} = (1 - ∫ x, sign (X x) ∂μ) / 2 := by
  classical
  let A := {x | X x = true}
  have h : (fun x => sign (X x)) = fun x => 1 - 2 * A.indicator (1 : Ω → ℝ) x := by
    funext x; cases e : X x <;> norm_num [A, sign, e]
  rw [h, integral_sub (integrable_const _) (.of_finite), integral_const_mul,
    integral_indicator_one (.of_discrete), integral_const]
  simp [A]

/-- For one present cue coordinate starting from zero, fix its effective cue gate and the
entire shared gate history. Independent Bernoulli(`p`) other input bits give the parity
probability at the number of open gates, even for histories of zero sampling mass. -/
theorem stored_fixed_gates {n : ℕ} (b : Bool) (p : I) (g : Fin n → Bool) :
    (Measure.pi (fun _ : Fin n => bernoulliMeasure true false p)).real
      {x | stored b true g x = true} = theta b p (gateCount g) := by
  rw [mass_of_sign]
  have h (x : Fin n → Bool) : sign (stored b true g x) =
      sign b * ∏ j, sign (g j && x j) := by
    simp [stored, sign_learn, List.map_ofFn, Fin.prod_ofFn, Function.comp_def]
  simp_rw [h]
  rw [integral_const_mul, integral_fintype_prod_eq_prod (fun j y => sign (g j && y))]
  have hi (j : Fin n) : (∫ y, sign (g j && y) ∂coin p) = if g j then 1 - 2 * (p : ℝ) else 1 := by
    rw [integral_bernoulliMeasure]
    cases g j <;> simp [sign]
    ring
  change (1 - sign b * (∏ j, ∫ y, sign (g j && y) ∂coin p)) / 2 = _
  simp_rw [hi]; rw [gate_power]; rfl

private lemma count_product {n : ℕ} {α : Type*} [MeasurableSpace α] [Finite α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsProbabilityMeasure μ]
    (A : Set α) (r : I) (hr : μ.real A = r) :
    HasLaw (fun x : Fin n → α => {j | x j ∈ A}.ncard) (binomial n r)
      (Measure.pi fun _ => μ) := by
  let E (j : Fin n) : Set (Fin n → α) := Function.eval j ⁻¹' A
  have hE (j) : MeasurableSet (E j) := .of_discrete
  have hi : iIndepSet E (Measure.pi fun _ => μ) := by
    apply (iIndepSet_iff_meas_biInter hE).2
    intro s
    apply (iIndepFun_pi (μ := fun _ : Fin n => μ) (X := fun _ => id)
      (fun _ => measurable_id.aemeasurable)).meas_biInter
    exact fun _ _ => ⟨A, .of_discrete, rfl⟩
  exact hi.hasLaw_ncard_binomial hE fun j =>
    ((measurePreserving_eval (fun _ : Fin n => μ) j).measureReal_preimage
      (MeasurableSet.of_discrete.nullMeasurableSet)).trans hr

/-- With independent effective gates of rate `q ∈ [0,1]` for `n` other indexed items,
their shared-neuron gate count has law `Bin(n,q)` (including `n = 0`). -/
theorem gateCount_hasLaw (n : ℕ) (q : I) :
    HasLaw (@gateCount n) (binomial n q) (Measure.pi fun _ => bernoulliMeasure true false q) :=
  count_product (coin q) {x | x = true} q (by simp)

/-- Sample the `d` active cue-coordinate columns independently. Within each column, the
Bernoulli(`w`) connection mask is independent of the entire family of `n` mutually independent
Bernoulli(`p`) input bits for the other indexed items. Both rates lie in `[0,1]`. -/
@[expose] noncomputable def columns (n d : ℕ) (p w : I) :
    Measure (Fin d → Bool × (Fin n → Bool)) :=
  Measure.pi fun _ => (bernoulliMeasure true false w).prod
    (Measure.pi fun _ => bernoulliMeasure true false p)

/-- Replay the fixed cue with `d` active coordinates, starting learning at zero. Count its
present active synapses after the cue gate `b` and the `n` other common gates `g`. -/
@[expose] noncomputable def replay {n d : ℕ} (b : Bool) (g : Fin n → Bool)
    (x : Fin d → Bool × (Fin n → Bool)) : ℕ :=
  {i | stored b (x i).1 g (x i).2 = true}.ncard

/-- With initially zero weights, a fixed distinguished cue with `d` active coordinates, its
effective gate `b` and an entire shared other-gate vector `g` fixed, independent masks of rate
`w` and other input bits of rate `p` give a binomial replay count, with parameter
`w * theta b p (gateCount g)`. This is a fixed-input law even for impossible gate histories. -/
theorem replay_fixed_gates {n : ℕ} (d : ℕ) (b : Bool) (g : Fin n → Bool) (p w : I) :
    HasLaw (replay (d := d) b g) (binomial d (w * theta b p (gateCount g))) (columns n d p w) := by
  refine count_product ((coin w).prod (Measure.pi fun _ : Fin n => coin p))
    {z : Bool × (Fin n → Bool) | stored b z.1 g z.2 = true} _ ?_
  have he : {z : Bool × (Fin n → Bool) | stored b z.1 g z.2 = true} =
      {true} ×ˢ {x | stored b true g x = true} := by
    ext ⟨m, x⟩; cases m <;> simp [stored]
  rw [he, measureReal_prod_prod, stored_fixed_gates]
  simp

private lemma real_fiber {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] [Finite α] [Finite β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (A : Set (α × β)) :
    (μ.prod ν).real A = ∫ x, ν.real {y | (x, y) ∈ A} ∂μ := by
  rw [← integral_indicator_one (μ := μ.prod ν) (s := A) .of_discrete, integral_prod _ .of_finite]
  apply integral_congr_ae
  filter_upwards with x
  rw [← integral_indicator_one (μ := ν) (s := {y | (x, y) ∈ A}) .of_discrete]
  rfl

/-- For `n` other indexed items and `d` active coordinates of a fixed cue, independently draw
one shared Bernoulli(`q`) gate per other item and the coordinate columns (independent masks of
rate `w`, input bits of rate `p`). The distinguished item's gate is not drawn here. -/
@[expose] noncomputable def otherLaw (n d : ℕ) (p q w : I) :=
  (Measure.pi fun _ : Fin n => bernoulliMeasure true false q).prod (columns n d p w)

instance isProbabilityMeasure_columns {n d : ℕ} {p w : I} :
    IsProbabilityMeasure (columns n d p w) := by
  unfold columns; infer_instance

instance isProbabilityMeasure_otherLaw {n d : ℕ} {p q w : I} :
    IsProbabilityMeasure (otherLaw n d p q w) := by
  unfold otherLaw; infer_instance

/-- With zero initial weights, a fixed cue of `d` active coordinates, cue gate `b` fixed,
independent Bernoulli masks `w`, input bits `p`, and `n` other shared gates `q`, the joint mass
of `k` other open gates and any replay-count event factors into a binomial gate mass and a
binomial replay law. This unnormalized formula also covers zero-probability events. -/
theorem replay_joint (n d : ℕ) (b : Bool) (p q w : I) (k : ℕ) (S : Set ℕ) :
    (otherLaw n d p q w).real {z | gateCount z.1 = k ∧ replay b z.1 z.2 ∈ S} =
      (binomial n q).real {k} * (binomial d (w * theta b p k)).real S := by
  classical
  let G := Measure.pi fun _ : Fin n => coin q
  let A := {g : Fin n → Bool | gateCount g = k}
  let R := (binomial d (w * theta b p k)).real S
  unfold otherLaw
  rw [real_fiber]
  have hf (g : Fin n → Bool) : (columns n d p w).real
      {x | (g, x) ∈ {z | gateCount z.1 = k ∧ replay b z.1 z.2 ∈ S}} =
        A.indicator (fun _ => R) g := by
    by_cases h : gateCount g = k
    · simpa [A, h, R] using (replay_fixed_gates d b g p w).measureReal_eq
        (p := fun c => c ∈ S) .of_discrete
    · simp [A, h]
  simp_rw [hf]
  rw [integral_indicator_const _ .of_discrete, smul_eq_mul]
  exact congrArg (· * R) ((gateCount_hasLaw n q).measureReal_eq
    (p := fun j => j = k) .of_discrete)

/-- For a zero-initialized neuron, fixed cue with `d` active coordinates and effective cue gate
`b` fixed, independent Bernoulli masks `w`, input bits `p`, and `n` other shared gates `q`, the
strict firing probability is the average of binomial tails over `Bin(n,q)` for any real threshold
`v`. A single tail at the marginal parameter `w * theta b (p*q) n` can differ from this mixture;
they agree, for example, when `n = 0`. -/
theorem firing_fixed_cue (n d : ℕ) (b : Bool) (p q w : I) (v : ℝ) :
    (otherLaw n d p q w).real {z | v < (replay b z.1 z.2 : ℝ)} =
      ∑ k ∈ Finset.Iic n, (binomial n q).real {k} *
        (binomial d (w * theta b p k)).real {c : ℕ | v < (c : ℝ)} := by
  let F := fun k => (binomial d (w * theta b p k)).real {c : ℕ | v < (c : ℝ)}
  unfold otherLaw
  rw [real_fiber]
  have hf (g : Fin n → Bool) : (columns n d p w).real {x | v < (replay b g x : ℝ)} =
      F (gateCount g) := (replay_fixed_gates d b g p w).measureReal_eq
        (p := fun c => v < (c : ℝ)) .of_discrete
  change (∫ g, (columns n d p w).real {x | v < (replay b g x : ℝ)} ∂_) = _
  simp_rw [hf]
  calc _ = ∫ k, F k ∂binomial n q :=
          (gateCount_hasLaw n q).integral_comp (f := F) Measurable.of_discrete.aestronglyMeasurable
       _ = _ := by simp only [integral_binomial, F, binomial_real_singleton, smul_eq_mul]

/-- Full sampling law at one neuron for a fixed distinguished item with `d` active cue bits:
its own Bernoulli(`q`) gate is independent of the other `n` shared gates, Bernoulli(`p`) input
bits and Bernoulli(`w`) masks. All rates are in `[0,1]`. -/
@[expose] noncomputable def sampleLaw (n d : ℕ) (p q w : I) :=
  (bernoulliMeasure true false q).prod (otherLaw n d p q w)

instance isProbabilityMeasure_sampleLaw {n d : ℕ} {p q w : I} :
    IsProbabilityMeasure (sampleLaw n d p q w) := by
  unfold sampleLaw; infer_instance

private lemma conditional_of_joint {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (A E : Set Ω) (hA : MeasurableSet A) (hpos : 0 < μ.real A)
    (t : ℝ) (hjoint : μ.real (A ∩ E) = μ.real A * t) : (cond μ A).real E = t := by
  rw [Measure.real_def, cond_apply hA, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← Measure.real_def, ← Measure.real_def, hjoint, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]

/-- For the zero-initialized single-neuron model with fixed `d`-active cue, independent
Bernoulli(`w`) masks, independent Bernoulli(`p`) input bits and one independent Bernoulli(`q`)
gate shared by all coordinates per indexed item, condition on cue gate `b` and exactly `k` of
`n` other gates. If that joint event has positive mass, **every** replay-count event has its
`Bin(d,w * theta b p k)` probability. No conditioning on absent gate histories is required. -/
theorem replay_conditional (n d : ℕ) (b : Bool) (p q w : I) (k : ℕ) (S : Set ℕ)
    (hpos : 0 < (sampleLaw n d p q w).real {z | z.1 = b ∧ gateCount z.2.1 = k}) :
    (cond (sampleLaw n d p q w) {z | z.1 = b ∧ gateCount z.2.1 = k}).real
      {z | replay z.1 z.2.1 z.2.2 ∈ S} = (binomial d (w * theta b p k)).real S := by
  apply conditional_of_joint _ _ _ .of_discrete hpos
  let H := (Fin n → Bool) × (Fin d → Bool × (Fin n → Bool))
  have he : {z : Bool × H | z.1 = b ∧ gateCount z.2.1 = k} ∩
      {z : Bool × H | replay z.1 z.2.1 z.2.2 ∈ S} =
      {b} ×ˢ {z : H | gateCount z.1 = k ∧ replay b z.1 z.2 ∈ S} := by
    ext ⟨c, g, x⟩; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_prod,
      Set.mem_singleton_iff]; aesop
  have hk : (otherLaw n d p q w).real {z | gateCount z.1 = k} = (binomial n q).real {k} := by
    simpa using replay_joint n d b p q w k Set.univ
  have ha : {z : Bool × H | z.1 = b ∧ gateCount z.2.1 = k} =
      {b} ×ˢ {z : H | gateCount z.1 = k} := rfl
  rw [he, ha]; unfold sampleLaw
  rw [measureReal_prod_prod, measureReal_prod_prod, replay_joint, hk, mul_assoc]

/-- With a deterministic cue of `d` active coordinates and initially zero weights, average the
strict firing law over its gate of rate `q`. For the source's core rule this is the plateau
probability itself, half the Eq. (1) plateau probability `f_q`.
The `n` other gates are shared per indexed item, and all gates, masks of rate `w`, and other
input bits of rate `p` are independently sampled. Each fixed-gate term is a mixture. -/
theorem firing_random_gate (n d : ℕ) (p q w : I) (v : ℝ) :
    (sampleLaw n d p q w).real {z | v < (replay z.1 z.2.1 z.2.2 : ℝ)} =
      (q : ℝ) * (otherLaw n d p q w).real {z | v < (replay true z.1 z.2 : ℝ)} +
      (1 - (q : ℝ)) * (otherLaw n d p q w).real {z | v < (replay false z.1 z.2 : ℝ)} := by
  unfold sampleLaw
  rw [real_fiber, integral_bernoulliMeasure]
  rfl

private lemma mean_gate_power {n : ℕ} (r : ℝ) (q : I) :
    (∫ g : Fin n → Bool, r ^ gateCount g ∂Measure.pi fun _ => coin q) =
      (q * r + (1 - (q : ℝ))) ^ n := by
  simp_rw [← gate_power]
  rw [integral_fintype_prod_eq_pow (fun y : Bool => if y then r else 1),
    integral_bernoulliMeasure]
  simp

/-- For a present active cue coordinate of a zero-initialized neuron, fix the distinguished
item's effective gate `b`. For the `n` other indexed items, the Bernoulli(`p`) input bits are
mutually independent, the Bernoulli(`q`) gates shared across coordinates are mutually independent,
and the two families are independent of each other. For `p,q ∈ [0,1]`, the final activation
probability is `theta b (p*q) n`. The fixed gate `b` need not have positive sampling probability. -/
theorem present_fixed_cue (n : ℕ) (b : Bool) (p q : I) :
    ((Measure.pi fun _ : Fin n => bernoulliMeasure true false q).prod
      (Measure.pi fun _ : Fin n => bernoulliMeasure true false p)).real
        {z | stored b true z.1 z.2 = true} = theta b (p * q) n := by
  rw [real_fiber]
  change (∫ g, (Measure.pi fun _ : Fin n => coin p).real {x | stored b true g x = true} ∂_) = _
  simp_rw [stored_fixed_gates]
  change (∫ g, (1 - sign b * (1 - 2 * (p : ℝ)) ^ gateCount g) / 2
    ∂Measure.pi fun _ : Fin n => coin q) = _
  rw [integral_div, integral_sub (integrable_const _) (.of_finite), integral_const_mul,
    mean_gate_power, integral_const]
  simp only [probReal_univ, one_smul]
  have h : (q : ℝ) * (1 - 2 * (p : ℝ)) + (1 - q) = 1 - 2 * ((p : ℝ) * q) := by ring
  rw [h]; rfl

/-- At a single active cue coordinate, independently draw its cue gate (`q`), connection mask
(`w`), the `n` other effective neuron gates (`q`) and other input bits (`p`). Grouping these
independent draws exposes the gate/mask observation and the remaining toggles. -/
@[expose] noncomputable def coordinateLaw (n : ℕ) (p q w : I) :=
  ((bernoulliMeasure true false q).prod (bernoulliMeasure true false w)).prod
    ((Measure.pi fun _ : Fin n => bernoulliMeasure true false q).prod
      (Measure.pi fun _ : Fin n => bernoulliMeasure true false p))

instance isProbabilityMeasure_coordinateLaw {n : ℕ} {p q w : I} :
    IsProbabilityMeasure (coordinateLaw n p q w) := by
  unfold coordinateLaw; infer_instance

/-- For any active cue coordinate `i` of a fixed cue of size `d`, project the full sampling law
onto its cue gate and mask, the `n` shared other gates, and its `n` other input bits. With
independent Bernoulli masks of rate `w`, bits of rate `p`, and shared item gates of rate `q`,
the image is exactly `coordinateLaw`, including deterministic rates and the empty history. -/
theorem measurePreserving_coordinate {n d : ℕ} (i : Fin d) (p q w : I) :
    MeasurePreserving (fun z => ((z.1, (z.2.2 i).1), (z.2.1, (z.2.2 i).2)))
      (sampleLaw n d p q w) (coordinateLaw n p q w) := by
  let G := Measure.pi fun _ : Fin n => coin q
  let X := Measure.pi fun _ : Fin n => coin p
  have col := measurePreserving_eval (fun _ : Fin d => (coin w).prod X) i
  have group := (measurePreserving_prodAssoc G (coin w) X).symm _
  have swap := (Measure.measurePreserving_swap (μ := G) (ν := coin w)).prod
    (MeasurePreserving.id X)
  have regroup := (measurePreserving_prodAssoc (coin w) G X).comp (swap.comp group)
  have other := regroup.comp ((MeasurePreserving.id G).prod col)
  exact ((measurePreserving_prodAssoc (coin q) (coin w) (G.prod X)).symm _).comp
    ((MeasurePreserving.id (coin q)).prod other)

/-- At one active coordinate in a fixed cue, start at zero, sample independent Bernoulli masks
`w`, bits `p` and shared item gates `q`. Given presence and distinguished gate `b` on an event
of positive mass, the `n` other indexed items give activation probability `theta b (p*q) n`.
At `w = 0` or an impossible cue gate this conditional interpretation does not apply. -/
theorem present_conditional (n : ℕ) (b : Bool) (p q w : I)
    (hp : 0 < ((bernoulliMeasure true false q).real {b}) * (w : ℝ)) :
    (cond (coordinateLaw n p q w) {z | z.1 = (b, true)}).real
      {z | stored z.1.1 z.1.2 z.2.1 z.2.2 = true} = theta b (p * q) n := by
  let H := (Fin n → Bool) × (Fin n → Bool)
  let A : Set (Bool × Bool) := {(b, true)}
  have hA : ((coin q).prod (coin w)).real A = (coin q).real {b} * (w : ℝ) := by
    have he : A = {b} ×ˢ {true} := by ext ⟨c,m⟩; simp [A, Prod.ext_iff]
    rw [he, measureReal_prod_prod]; simp
  have ha : {z : (Bool × Bool) × H | z.1 = (b, true)} = A ×ˢ Set.univ := by ext; simp [A]
  have hbase : (coordinateLaw n p q w).real {z | z.1 = (b, true)} =
      (coin q).real {b} * (w : ℝ) := by
    rw [ha, coordinateLaw, measureReal_prod_prod, hA]; simp
  apply conditional_of_joint _ _ _ .of_discrete (hbase.symm ▸ hp)
  have he : {z : (Bool × Bool) × H | z.1 = (b, true)} ∩
      {z : (Bool × Bool) × H | stored z.1.1 z.1.2 z.2.1 z.2.2 = true} =
      A ×ˢ {z : H | stored b true z.1 z.2 = true} := by
    ext ⟨c, g, x⟩; change (c = (b, true) ∧ _) ↔ (c = (b, true) ∧ _)
    constructor <;> rintro ⟨rfl, h⟩ <;> exact ⟨rfl, h⟩
  rw [he, hbase, coordinateLaw, measureReal_prod_prod, hA, present_fixed_cue]

/-- In the full zero-initialized neuron with a fixed `d`-active cue, independent Bernoulli(`w`)
masks and Bernoulli(`p`) inputs, and one independent shared Bernoulli(`q`) gate per item, fix an
active coordinate `i`. Given its presence and cue gate `b` on a positive-mass event, its final
activation probability after `n` other items is `theta b (p*q) n`, on the same sample space
as the replay count. -/
theorem present_conditional_sampleLaw {n d : ℕ} (i : Fin d) (b : Bool) (p q w : I)
    (hp : 0 < (bernoulliMeasure true false q).real {b} * (w : ℝ)) :
    (cond (sampleLaw n d p q w) {z | z.1 = b ∧ (z.2.2 i).1 = true}).real
      {z | stored z.1 (z.2.2 i).1 z.2.1 (z.2.2 i).2 = true} = theta b (p * q) n := by
  let π := fun z : Bool × (Fin n → Bool) × (Fin d → Bool × (Fin n → Bool)) =>
    ((z.1, (z.2.2 i).1), (z.2.1, (z.2.2 i).2))
  let A := {u : (Bool × Bool) × (Fin n → Bool) × (Fin n → Bool) | u.1 = (b, true)}
  let E := {u : (Bool × Bool) × (Fin n → Bool) × (Fin n → Bool) |
    stored u.1.1 u.1.2 u.2.1 u.2.2 = true}
  have hπ : MeasurePreserving π (sampleLaw n d p q w) (coordinateLaw n p q w) :=
    measurePreserving_coordinate i p q w
  have hA : {z | z.1 = b ∧ (z.2.2 i).1 = true} = π ⁻¹' A := by
    ext z; simp [π, A, Prod.ext_iff]
  rw [hA]
  change (cond (sampleLaw n d p q w) (π ⁻¹' A)).real (π ⁻¹' E) = _
  calc _ = (cond (coordinateLaw n p q w) A).real E := by
         simp only [Measure.real_def, cond_apply MeasurableSet.of_discrete,
           ← Set.preimage_inter, hπ.measure_preimage MeasurableSet.of_discrete.nullMeasurableSet]
       _ = _ := present_conditional n b p q w hp

/-- For a fixed present active cue synapse initially off, `n` other independent Bernoulli(`p`)
inputs and shared Bernoulli(`q`) gates give a fixed-gate activation gap of `(1-2pq)^n`.
The source's core rule uses plateau probability `q`; the plateau probability `f_q` of its Eq. (1)
rule is `2q`. The gap formula also covers the empty history. -/
theorem gate_gap (n : ℕ) (p q : I) :
    (theta true (p * q) n : ℝ) - theta false (p * q) n = (1 - 2 * ((p : ℝ) * q)) ^ n := by
  let t := (1 - 2 * ((p : ℝ) * q)) ^ n
  change (1 - -1 * t) / 2 - (1 - 1 * t) / 2 = t
  ring

/-- With a present active cue coordinate initially off, independent input bits `p` and shared
item gates `q`, the fixed cue-gate activation gap tends to zero when `0 < 2pq < 1`. -/
theorem gate_gap_tendsto (p q : I) (h₀ : 0 < 2 * ((p : ℝ) * q)) (h₁ : 2 * ((p : ℝ) * q) < 1) :
    Filter.Tendsto (fun n => (theta true (p * q) n : ℝ) - theta false (p * q) n)
      Filter.atTop (nhds 0) := by
  simp_rw [gate_gap]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)

/-- For a fixed cue with `d` active coordinates, no realization can have more than `d`
active inputs to replay, regardless of gate, input, or mask values. -/
theorem replay_le {n d : ℕ} (b : Bool) (g : Fin n → Bool) (x : Fin d → Bool × (Fin n → Bool)) :
    replay b g x ≤ d := by
  simpa [replay] using Set.ncard_le_ncard (Set.subset_univ {i | stored b (x i).1 g (x i).2 = true})

/-- Reordering the actual toggles, including the distinguished item's toggle, does not alter
the final binary weight for any initial value. Repeated item presentations are retained. -/
theorem learn_perm (initial : Bool) {s t : List Bool} (h : s.Perm t) :
    learn initial s = learn initial t := by simp only [learn_eq_xor, h.count_eq true]

/-- At one neuron with a fixed cue of `d` active coordinates, sample mutually independent
Bernoulli(`q`) item gates (one shared gate per item), Bernoulli(`w`) coordinate masks and
Bernoulli(`p`) input bits for each other item and coordinate. All draws, within and across
these families, are independent, with `p,q,w ∈ [0,1]`. The probability of observing cue gate `b`
and exactly `k` open gates among the `n` other items is
`(if b then q else 1 - q) * (binomial n q).real {k}`. When this mass is zero, the observation
cannot be used to interpret a replay law as a conditional probability. -/
theorem observed_mass (n d : ℕ) (b : Bool) (p q w : I) (k : ℕ) :
    (sampleLaw n d p q w).real {z | z.1 = b ∧ gateCount z.2.1 = k} =
      (if b then (q : ℝ) else 1 - q) * (binomial n q).real {k} := by
  have hk : (otherLaw n d p q w).real {z | gateCount z.1 = k} = (binomial n q).real {k} := by
    simpa using replay_joint n d b p q w k Set.univ
  change ((bernoulliMeasure true false q).prod (otherLaw n d p q w)).real
    ({b} ×ˢ {z | gateCount z.1 = k}) = _
  rw [measureReal_prod_prod, hk]; cases b <;> simp

/-- For a fixed cue of `d` active bits, zero initial weights, independent Bernoulli masks `w`,
other input bits `p` and shared gates `q` per indexed item, conditioning only on the cue gate
at positive mass gives the fixed-input firing law (hence the mixture over `n` other gates). -/
theorem firing_conditional (n d : ℕ) (b : Bool) (p q w : I) (v : ℝ)
    (hp : 0 < (bernoulliMeasure true false q).real {b}) :
    (cond (sampleLaw n d p q w) {z | z.1 = b}).real
      {z | v < (replay z.1 z.2.1 z.2.2 : ℝ)} =
      (otherLaw n d p q w).real {z | v < (replay b z.1 z.2 : ℝ)} := by
  let H := (Fin n → Bool) × (Fin d → Bool × (Fin n → Bool))
  have ha : {z : Bool × H | z.1 = b} = {b} ×ˢ Set.univ := by ext; simp
  have hm : (sampleLaw n d p q w).real {z | z.1 = b} = (coin q).real {b} := by
    rw [ha, sampleLaw, measureReal_prod_prod]; simp
  apply conditional_of_joint _ _ _ .of_discrete (hm.symm ▸ hp)
  have he : {z : Bool × H | z.1 = b} ∩ {z : Bool × H | v < (replay z.1 z.2.1 z.2.2 : ℝ)} =
      {b} ×ˢ {z : H | v < (replay b z.1 z.2 : ℝ)} := by
    ext ⟨c, g, x⟩; change (c = b ∧ _) ↔ (c = b ∧ _)
    constructor <;> rintro ⟨rfl, h⟩ <;> exact ⟨rfl, h⟩
  rw [he, hm, sampleLaw, measureReal_prod_prod]

/-- With zero initial weights and a present active coordinate of the distinguished cue,
independent Bernoulli(`p`) input bits and shared item gates of rate `q` yield a fixed-gate
activation probability above one half for an open cue gate and below one half for a closed one,
for every finite number `n` of other items when `2pq < 1` (including `pq = 0`). These are
synapse probabilities, not firing probabilities; conditioning requires positive event mass. -/
theorem parity_straddles_half (p q : I) (n : ℕ) (h : 2 * ((p : ℝ) * q) < 1) :
    (1/2 : ℝ) < theta true (p * q) n ∧ (theta false (p * q) n : ℝ) < 1/2 := by
  let s := (1 - 2 * ((p : ℝ) * q)) ^ n
  have hs : 0 < s := pow_pos (sub_pos.mpr h) _
  change 1/2 < (1 - -1 * s) / 2 ∧ (1 - 1 * s) / 2 < 1/2
  constructor <;> linarith

end Domains.Biology.Neuroscience.BinaryBTSP
