/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.InformationMeasures
public import Mathlib.Probability.Distributions.Bernoulli

/-! # Capacity of a binary Z channel

The input $0$ always gives output $0$; the input $1$ changes to $0$ with probability $f$.
Mutual information and capacity are in bits. `Real.binEntropy` uses the natural logarithm.

-/

@[expose] public section

namespace InformationTheory

open Real Set MeasureTheory ProbabilityTheory

/-- The logistic point maximizes entropy minus a linear penalty, strictly away from that
point, on the whole closed probability interval. -/
private lemma logistic_entropy_max (a : ℝ) :
    let y := 1 / (1 + exp a)
    binEntropy y - y * a = log (1 + exp (-a)) ∧
      ∀ z ∈ Icc (0 : ℝ) 1, z ≠ y → binEntropy z - z * a < log (1 + exp (-a)) := by
  intro y
  have hd : 0 < 1 + exp a := by positivity
  have hy : 0 < y := one_div_pos.mpr hd
  have hy1 : y < 1 := (div_lt_one hd).mpr (by linarith [exp_pos a])
  have hc : 1 - y = exp a / (1 + exp a) := by dsimp [y]; field_simp; ring
  have hly : log y = -log (1 + exp a) := by simp [y, one_div]
  have hlc : log (1 - y) = a - log (1 + exp a) := by
    rw [hc, log_div (exp_ne_zero _) hd.ne', log_exp]
  have hlog : log (1 + exp (-a)) = log (1 + exp a) - a := by
    have hid : 1 + exp (-a) = (1 + exp a) / exp a := by
      rw [exp_neg]; field_simp; ring
    rw [hid, log_div hd.ne' (exp_ne_zero _), log_exp]
  have heq : binEntropy y - y * a = log (1 + exp (-a)) := by
    simp only [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog_def, hly, hlc, hlog]
    ring
  refine ⟨heq, fun z hz hzy ↦ ?_⟩
  have hder : HasDerivAt binEntropy a y := by
    convert hasDerivAt_binEntropy hy.ne' hy1.ne using 1
    rw [hlc, hly]; ring
  have hym : y ∈ Icc (0 : ℝ) 1 := ⟨hy.le, hy1.le⟩
  rw [← heq]
  rcases hzy.lt_or_gt with h | h
  · have hs := strictConcave_binEntropy.lt_slope_of_hasDerivAt hz hym h hder
    rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr h)] at hs
    linarith
  · have hs := strictConcave_binEntropy.slope_lt_of_hasDerivAt hym hz h hder
    rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr h)] at hs
    linarith

/-- At interior crossover the optimal input mass is strictly between zero and a half. -/
private theorem zChannel_optimalInput_mem_Ioo {f : ℝ} (hf₀ : 0 < f) (hf₁ : f < 1) :
    let a := binEntropy f / (1 - f)
    (1 / (1 + exp a) / (1 - f)) ∈ Ioo (0 : ℝ) (1 / 2) := by
  intro a
  have hd : 0 < 1 - f := sub_pos.mpr hf₁
  have hpos : 0 < 1 + f := by positivity
  have hratio : (1 + f) / (1 - f) < exp a := by
    apply (log_lt_iff_lt_exp (div_pos hpos hd)).mp
    rw [log_div hpos.ne' hd.ne']
    change _ < binEntropy f / (1 - f)
    rw [lt_div_iff₀ hd, binEntropy_eq_negMulLog_add_negMulLog_one_sub,
      negMulLog_def]
    have h₁ := log_lt_sub_one_of_pos hf₀ hf₁.ne
    have h₂ := log_lt_sub_one_of_pos hpos (by linarith : 1 + f ≠ 1)
    nlinarith [mul_lt_mul_of_pos_left h₁ hf₀, mul_lt_mul_of_pos_left h₂ hd]
  refine ⟨by positivity, ?_⟩
  rw [div_lt_iff₀ hd, div_lt_iff₀ (by positivity : 0 < 1 + exp a)]
  nlinarith [(div_lt_iff₀ hd).mp hratio]

/-- **Z-channel entropy maximum and unique optimizer.** The closed input interval is
allowed and `f=0` is included: in that case the optimizer is `1/2` and the value is `log 2`. -/
private theorem zChannel_entropy_optimization {f : ℝ} (hf₀ : 0 ≤ f) (hf₁ : f < 1) :
    let a := binEntropy f / (1 - f)
    let p₀ := 1 / (1 + exp a) / (1 - f)
    let C := log (1 + exp (-a))
    binEntropy (p₀ * (1 - f)) - p₀ * binEntropy f = C ∧
      ∀ p ∈ Icc (0 : ℝ) 1, binEntropy (p * (1 - f)) - p * binEntropy f ≤ C ∧
        (binEntropy (p * (1 - f)) - p * binEntropy f = C ↔ p = p₀) := by
  intro a p₀ C
  let y := 1 / (1 + exp a)
  have hd : 0 < 1 - f := sub_pos.mpr hf₁
  have hscale (p : ℝ) : p * binEntropy f = (p * (1 - f)) * a := by
    dsimp [a]; field_simp
  have hy : p₀ * (1 - f) = y := div_mul_cancel₀ _ hd.ne'
  obtain ⟨heq, hlt⟩ := logistic_entropy_max a
  have hatt : binEntropy (p₀ * (1 - f)) - p₀ * binEntropy f = C := by
    rw [hscale, hy]; exact heq
  refine ⟨hatt, fun p hp ↦ ?_⟩
  rcases eq_or_ne p p₀ with rfl | hne
  · simp [hatt]
  · have hyne : p * (1 - f) ≠ y := fun he ↦ hne ((eq_div_iff hd.ne').mpr he)
    have hmem : p * (1 - f) ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg hp.1 hd.le, (mul_le_of_le_one_right hp.1 (by linarith)).trans hp.2⟩
    have hstrict := hlt _ hmem hyne
    rw [hscale]
    exact ⟨hstrict.le, iff_of_false hstrict.ne hne⟩

/-- **Binary Z channel.** For crossover probability $0 ≤ f ≤ 1$, input $0$ is transmitted
without error and input $1$ gives output `true` with probability $1-f$.

Source: D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge
University Press (2003). Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to
Learning*, author edition of August 16, 2024, Table 19.1, p. 372, gives the transition matrix:
zero is fixed and one becomes zero with the crossover probability.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> The definition here is this
formalization’s own. -/
noncomputable def zChannel (f : Icc (0 : ℝ) 1) : Bool → PMF Bool
  | false => PMF.pure false
  | true => (bernoulliMeasure true false (unitInterval.symm f)).toPMF

/-- **Input-output law of the Z channel.** First draw a bit from $p$, then draw its output
from the corresponding row of the Z channel with crossover probability $f$.

Source: D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge
University Press (2003). Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to
Learning*, author edition of August 16, 2024, §19.3, p. 380, represents the channel output as
the product of the input bit and an independent Bernoulli bit. The joint law is constructed
here using the two conditional rows.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> The definition here is this
formalization’s own. -/
noncomputable def zChannelJoint (f : Icc (0 : ℝ) 1) (p : PMF Bool) : PMF (Bool × Bool) :=
  p.bind fun x ↦ (zChannel f x).map (Prod.mk x)

/-- **Mutual information of the Z channel.** For any input law with $t=P(X=1)$ and any
crossover probability $f ∈ [0,1]$, the mutual information in bits is
$[h(t(1-f))-t h(f)]/\log 2$, where $h$ is binary entropy in nats.

Source: D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge
University Press (2003). Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to
Learning*, author edition of August 16, 2024, §19.3, p. 380, gives the binary-entropy
expression for mutual information at input bias $p$. Its bit-valued form using natural-log
binary entropy is proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> The statement and proof here
are this formalization’s own. -/
theorem zChannel_finiteMutualInformation (f : Icc (0 : ℝ) 1) (p : PMF Bool) :
    finiteMutualInformation (zChannelJoint f p) =
      (binEntropy ((p true).toReal * (1 - f)) - (p true).toReal * binEntropy f) / log 2 := by
  let q := zChannelJoint f p
  have hatom (x y : Bool) : (q (x, y)).toReal = (p x).toReal *
      (if x then (if y then 1 - (f : ℝ) else f) else (if y then 0 else 1)) := by
    cases x <;> cases y <;>
      simp [q, zChannelJoint, zChannel, PMF.bind_apply, PMF.map_apply, tsum_fintype,
        Measure.toPMF_apply, PMF.pure_apply, ENNReal.toReal_mul]
  have hfst : ((q.map Prod.fst) true).toReal = (p true).toReal := by
    rw [PMF.toReal_map_fst_apply, Fintype.sum_bool, hatom, hatom]
    simp; ring
  have hsnd : ((q.map Prod.snd) true).toReal = (p true).toReal * (1 - f) := by
    rw [PMF.toReal_map_snd_apply, Fintype.sum_bool, hatom, hatom]; simp
  have hjoint : shannonEntropy q = shannonEntropy p + (p true).toReal * binEntropy f / log 2 := by
    simp [shannonEntropy, Fintype.sum_prod_type, hatom, negMulLog_mul,
      binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    ring
  change finiteMutualInformation q = _
  rw [finiteMutualInformation_eq, hjoint, shannonEntropy_eq_binEntropy_div_log_two p,
    shannonEntropy_eq_binEntropy_div_log_two (q.map Prod.fst),
    shannonEntropy_eq_binEntropy_div_log_two (q.map Prod.snd), hfst, hsnd]
  ring

/-- **Capacity and maximizing input of the Z channel.** For $0 ≤ f < 1$, put
$a=h(f)/(1-f)$, where $h$ is binary entropy in nats. The supremum of mutual information over
all input laws is
$C=\log_2(1+e^{-a})$ bits. It is attained, and a law attains it exactly when its mass
on input $1$ is $1/((1-f)(1+e^a))$.

Source: D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge
University Press (2003). Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to
Learning*, author edition of August 16, 2024, §19.3, pp. 380–381, gives the optimizing input
bias and evaluates capacity by inserting it into the binary-entropy expression. The closed
bit-capacity formula and the characterization of all maximizers for $0\le f<1$ are proved
here. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> The statement and proof
here are this formalization’s own. -/
theorem zChannel_capacity {f : Icc (0 : ℝ) 1} (hf : (f : ℝ) < 1) :
    let a := binEntropy f / (1 - f)
    let C := logb 2 (1 + exp (-a))
    (⨆ p : PMF Bool, finiteMutualInformation (zChannelJoint f p)) = C ∧
      (∃ p : PMF Bool, finiteMutualInformation (zChannelJoint f p) = C) ∧
      ∀ p : PMF Bool, finiteMutualInformation (zChannelJoint f p) = C ↔
        (p true).toReal = 1 / ((1 - f) * (1 + exp a)) := by
  intro a C
  let t := 1 / (1 + exp a) / (1 - (f : ℝ))
  have ht : t ∈ Icc (0 : ℝ) 1 := by
    rcases eq_or_lt_of_le f.property.1 with hz | hpos
    · norm_num [t, a, ← hz]
    · have h := zChannel_optimalInput_mem_Ioo hpos hf
      exact ⟨h.1.le, h.2.le.trans (by norm_num)⟩
  have ht' : t = 1 / ((1 - f) * (1 + exp a)) := by simp only [t, div_div, mul_comm]
  obtain ⟨_, hall⟩ := zChannel_entropy_optimization f.property.1 hf
  have hlog : 0 < log 2 := log_pos one_lt_two
  have hinfo (p : PMF Bool) : finiteMutualInformation (zChannelJoint f p) ≤ C ∧
      (finiteMutualInformation (zChannelJoint f p) = C ↔ (p true).toReal = t) := by
    have hp : (p true).toReal ∈ Icc (0 : ℝ) 1 := ⟨ENNReal.toReal_nonneg,
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using p.coe_le_one true)⟩
    obtain ⟨hle, heq⟩ := hall (p true).toReal hp
    rw [zChannel_finiteMutualInformation]
    exact ⟨div_le_div_of_nonneg_right hle hlog.le, (div_left_inj₀ hlog.ne').trans heq⟩
  let p := (bernoulliMeasure true false (⟨t, ht⟩ : unitInterval)).toPMF
  have he : finiteMutualInformation (zChannelJoint f p) = C :=
    (hinfo p).2.mpr (by simp [p, Measure.toPMF_apply])
  refine ⟨le_antisymm (ciSup_le fun r ↦ (hinfo r).1) ?_, ⟨p, he⟩, ?_⟩
  · rw [← he]
    exact le_ciSup ⟨C, forall_mem_range.mpr fun r ↦ (hinfo r).1⟩ p
  · intro r
    rw [← ht']; exact (hinfo r).2

/-- **Strict bias of the maximizing input.** If $0<f<1$, every capacity-achieving Z-channel
input has mass strictly between $0$ and $1/2$ on input $1$.

Source: D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge
University Press (2003). Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to
Learning*, author edition of August 16, 2024, §19.3, p. 380, describes the optimal bias
decreasing from one half at zero crossover towards $1/e$ as crossover approaches one. The
strict bounds for every maximizing law at interior crossover are proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> The statement and proof here
are this formalization’s own. -/
theorem zChannel_capacityAchiever_true_lt_half {f : Icc (0 : ℝ) 1}
    (hf₀ : 0 < (f : ℝ)) (hf₁ : (f : ℝ) < 1) (p : PMF Bool)
    (hp : finiteMutualInformation (zChannelJoint f p) =
      ⨆ r : PMF Bool, finiteMutualInformation (zChannelJoint f r)) :
    (p true).toReal ∈ Ioo (0 : ℝ) (1 / 2) := by
  have h := zChannel_capacity hf₁
  rw [(h.2.2 p).mp (hp.trans h.1)]
  simpa only [div_div, mul_comm] using zChannel_optimalInput_mem_Ioo hf₀ hf₁

/-- **Completely noisy endpoint.** At $f=1$ mutual information is zero for every input law.

Source: D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge
University Press (2003). Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to
Learning*, author edition of August 16, 2024, Table 19.1, p. 372, gives the channel rows.
Their constant-output endpoint and the zero mutual information for every input there are
proved here. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> The statement
and proof here are this formalization’s own. -/
@[simp] theorem zChannel_finiteMutualInformation_one (p : PMF Bool) :
    finiteMutualInformation (zChannelJoint 1 p) = 0 := by
  simp [zChannel_finiteMutualInformation]

end InformationTheory
