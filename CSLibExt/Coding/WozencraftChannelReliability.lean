/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.Wozencraft
public import CSLibExt.Coding.BoundedDistanceBSC
public import MathlibExt.InformationTheory.HammingBallVolume
public import MathlibExt.InformationTheory.HammingBall
public import Mathlib.Algebra.BigOperators.Expect
import MathlibExt.Probability.HoeffdingBounded
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

/-!
# Reliability of the Wozencraft ensemble on the binary symmetric channel

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §10.5, Exercise 10.5, p. 196.
-/

public section

namespace Cslib.CodingTheory.WozencraftChannelReliability

open Justesen BoundedDistanceBSC Finset Real MeasureTheory ProbabilityTheory

private abbrev W (t : ℕ) := Fin (t + t) → ZMod 2
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {t : ℕ}

private def cand (φ : F ≃+ (Fin t → ZMod 2)) (u : Fˣ) (T : Finset (W t)) (y : W t) :=
  univ.filter fun a : F ↦ y - wozencraftEncode φ u a ∈ T

/-- **Unique typical-noise decoder for a Wozencraft multiplier.** Identify a finite field $F$
additively with $t$ bits. For a unit $u$, a received word $y$ of length $2t$, and a finite set
$T$ of accepted noise words, return the unique field symbol $a$ for which subtracting its
Wozencraft encoding from $y$ leaves an element of $T$. Return `none` for no match or a tie.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §10.5, Exercise 10.5, p. 196, asks for a decoder under BSC noise
but does not prescribe one. The unique accepted-noise-set decoder with failure on ties is
defined here. -/
def decode (φ : F ≃+ (Fin t → ZMod 2)) (u : Fˣ) (T : Finset (Fin (t + t) → ZMod 2))
    (y : Fin (t + t) → ZMod 2) : Option F :=
  let C := cand φ u T y
  if C.card = 1 then some (∑ a ∈ C, a) else none

/-- **Competing multipliers for a fixed noise word.** Given an additive $t$-bit field labeling,
received noise $z$ and allowed noise set $T$ in length $2t$, retain units $u$ for which some
nonzero message difference $d$ has $z-E_u(d)\in T$, with $E_u$ the Wozencraft encoder. This
counts competitors independently of the transmitted field symbol. It does not require $z\in T$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §10.5, Exercise 10.5, p. 196. The exercise asks for reliability of
Wozencraft codes. The set of competing multipliers for a particular noise word and an arbitrary
allowed set is introduced here. -/
def competitors (φ : F ≃+ (Fin t → ZMod 2)) (T : Finset (Fin (t + t) → ZMod 2))
    (z : Fin (t + t) → ZMod 2) :=
  univ.filter fun u : Fˣ ↦ ∃ d : F, d ≠ 0 ∧ z - wozencraftEncode φ u d ∈ T

omit [DecidableEq F] in
private theorem single (φ : F ≃+ (Fin t → ZMod 2)) (u : Fˣ) (T : Finset (W t)) (y : W t) (a : F) :
    decode φ u T y = some a ↔ cand φ u T y = {a} := by
  unfold decode; dsimp only; split_ifs with h
  · obtain ⟨b,hb⟩ := card_eq_one.mp h; simp [hb]
  · simp only [false_iff]; intro hs; simp [hs] at h

/-- **Message-independent success event.** For any fixed Wozencraft unit $u$, additive binary
field labeling, allowed noise set $T$ and length-$2t$ noise word $z$, the decoder returns the
transmitted symbol $a$ exactly when $z\in T$ and $u$ has no competing message difference for
that noise. This holds pointwise in $z$, not merely after averaging over transmitted messages.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §10.5, Exercise 10.5, p. 196, asks for a maximal-error BSC
guarantee. The pointwise, message-independent success criterion for this specific decoder is
proved here.
-/
theorem decode_correct_iff (φ : F ≃+ (Fin t → ZMod 2)) (u : Fˣ) (T : Finset (Fin (t + t) → ZMod 2))
    (z : Fin (t + t) → ZMod 2) (a : F) :
    decode φ u T (wozencraftEncode φ u a + z) = some a ↔ z ∈ T ∧ u ∉ competitors φ T z := by
  let E := wozencraftEncode φ u
  let C := cand φ u T (E a + z)
  have hc (b : F) : b ∈ C ↔ z - E (b - a) ∈ T := by
    simp only [C, cand, mem_filter, mem_univ, true_and, map_sub]
    change E a + z - E b ∈ T ↔ z - (E b - E a) ∈ T
    rw [show E a + z - E b = z - (E b - E a) by abel]
  rw [single]
  change C = {a} ↔ _
  constructor
  · intro h
    refine ⟨by simpa [h, E] using (hc a).mp (h ▸ mem_singleton_self a), ?_⟩
    intro hu
    obtain ⟨d,hd,ht⟩ := (mem_filter.mp hu).2
    have hb := (hc (d+a)).mpr (by simpa [E] using ht)
    rw [h, mem_singleton] at hb; exact hd (by simpa using hb)
  · rintro ⟨hz,hu⟩; ext b; rw [hc, mem_singleton]
    constructor
    · intro h; by_contra ne
      exact hu (mem_filter.mpr ⟨mem_univ _, b-a, sub_ne_zero.mpr ne, h⟩)
    · rintro rfl; simpa using hz

/-- **At most one competing multiplier per allowed noise word.** For an additive $t$-bit
field labeling, fix any length-$2t$ word $z$ and allowed noise set $T$. The number of nonzero
multipliers admitting a competitor is at most $|T|$. No distribution on $z$ is assumed.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §10.3, proof of Theorem 10.3.1, p. 194, counts at most one
multiplier for a fixed nonzero codeword. For the reliability question of §10.5, Exercise 10.5,
p. 196, the bound of |T| competitors for fixed noise is proved here. -/
theorem card_competitors_le (φ : F ≃+ (Fin t → ZMod 2)) (T : Finset (Fin (t + t) → ZMod 2))
    (z : Fin (t + t) → ZMod 2) : (competitors φ T z).card ≤ T.card := by
  let D := competitors φ T z
  have wit (u : D) : ∃ d : F, d ≠ 0 ∧ z - wozencraftEncode φ u.val d ∈ T :=
    (mem_filter.mp u.property).2
  choose d hd ht using wit
  let f (u : D) : T := ⟨z - wozencraftEncode φ u.val (d u), ht u⟩
  have inj : Function.Injective f := by
    intro u v he
    have h := sub_right_inj.mp (show z - wozencraftEncode φ u.val (d u) =
      z - wozencraftEncode φ v.val (d v) from congrArg Subtype.val he)
    exact Subtype.ext (((wozencraftEncode_eq_iff φ).mp h).2.resolve_left (hd u))
  simpa using Fintype.card_le_of_injective f inj

private noncomputable def risk (φ : F ≃+ (Fin t → ZMod 2)) (ν : Measure (W t)) (T : Finset (W t))
    (u : Fˣ) := ν.real {z | ¬(z ∈ T ∧ u ∉ competitors φ T z)}

private theorem risk_eq (φ : F ≃+ (Fin t → ZMod 2)) (ν : Measure (W t)) (T : Finset (W t))
    (u : Fˣ) (a : F) : ν.real {z | decode φ u T (wozencraftEncode φ u a + z) ≠ some a} =
      risk φ ν T u := by
  apply congrArg ν.real; ext z; exact not_congr (decode_correct_iff φ u T z a)

/-- **Mean and maximal error bound under additive noise.** For a field additively labeled by
$t$ bits, let $T$ be any set of length-$2t$ noise words and let $\nu$ be any probability law on
additive noise, the same for every message. For uniform nonzero multiplier the expected error is
at most $\nu(T^c)+\min(1,|T|/(2^t-1))$ for each message. A single multiplier meets this bound
for every message simultaneously. The denominator counts units and is positive for such a field.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §10.5, Exercise 10.5, p. 196, asks about BSC error. The estimate
ν(Tᶜ)+min(1,|T|/(2^t−1)) and simultaneous message guarantee for a general additive noise law
are proved here. -/
theorem additive_error_bound (φ : F ≃+ (Fin t → ZMod 2)) (ν : Measure (Fin (t + t) → ZMod 2))
    [IsProbabilityMeasure ν] (T : Finset (Fin (t + t) → ZMod 2)) :
    let b := ν.real {z | z ∉ T} + min 1 ((T.card : ℝ) / ((2 : ℝ) ^ t - 1))
    (∀ a, univ.expect (fun u : Fˣ ↦ ν.real {z | decode φ u T (wozencraftEncode φ u a + z) ≠ some a})
      ≤ b) ∧ ∃ u : Fˣ, ∀ a,
      ν.real {z | decode φ u T (wozencraftEncode φ u a + z) ≠ some a} ≤ b := by
  let den := Fintype.card Fˣ
  have hden : (0 : ℝ) < den := Nat.cast_pos.mpr Fintype.card_pos
  have hq : Fintype.card F = 2 ^ t := by simpa [ZMod.card] using Fintype.card_congr φ.toEquiv
  have hcard : (den : ℝ) = 2 ^ t - 1 := by
    dsimp [den]
    rw [Fintype.card_units, Nat.cast_sub (show 1 ≤ Fintype.card F from Fintype.card_pos), hq]
    push_cast; rfl
  let I (z : W t) (u : Fˣ) : ℝ := if ¬(z ∈ T ∧ u ∉ competitors φ T z) then 1 else 0
  let f := min 1 ((T.card : ℝ) / den)
  have hf : 0 ≤ f := le_min zero_le_one (div_nonneg (Nat.cast_nonneg _) hden.le)
  have per (z : W t) : univ.expect (I z) ≤ (if z ∉ T then 1 else 0) + f := by
    by_cases hz : z ∈ T
    · have hI : I z = fun u ↦ if u ∈ competitors φ T z then (1 : ℝ) else 0 := by ext; simp [I, hz]
      rw [hI, expect_eq_sum_div_card, sum_boole, filter_mem_eq_inter, univ_inter, card_univ]
      simp only [hz, not_true_eq_false, ite_false, zero_add]
      exact le_min ((div_le_one hden).mpr (by exact_mod_cast card_le_univ _))
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_competitors_le φ T z)) hden.le)
    · have hI : I z = fun _ ↦ 1 := by ext; simp [I, hz]
      rw [hI, expect_const univ_nonempty]; simp [hz, hf]
  have atoms (P : W t → Prop) [DecidablePred P] :
      (∑ z, if P z then ν.real {z} else 0) = ν.real {z | P z} := by
    rw [← sum_filter, sum_measureReal_singleton]; congr 1; ext; simp
  have atom (u : Fˣ) : risk φ ν T u = ∑ z, ν.real {z} * I z u := by
    rw [risk, ← atoms]; simp [I, mul_ite]
  have mean : univ.expect (risk φ ν T) ≤ ν.real {z | z ∉ T} + f := by
    change univ.expect (fun u ↦ risk φ ν T u) ≤ _
    simp_rw [atom, expect_sum_comm, ← mul_expect]
    calc _ ≤ ∑ z, ν.real {z} * ((if z ∉ T then 1 else 0) + f) :=
           sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (per z) measureReal_nonneg
         _ = _ := by
           simp only [mul_add, sum_add_distrib, ← sum_mul, mul_ite, mul_one, mul_zero]
           rw [atoms, sum_measureReal_singleton]; simp
  obtain ⟨u,_,hu⟩ := univ.exists_min_image (risk φ ν T) univ_nonempty
  simp_rw [risk_eq, ← hcard]
  exact ⟨fun _ ↦ mean, u, fun _ ↦ (le_expect univ_nonempty hu).trans mean⟩

private theorem bsc_tail (t : ℕ) (ht : 0 < t) (p : unitInterval) {r : ℝ} (hpr : (p : ℝ) < r) :
    (bscMeasure t p p.2.1 p.2.2).real {z | z ∉ Hamming.ball (0 : Fin t → ZMod 2) ⌊r * t⌋₊} ≤
      exp (-2 * t * (r-p) ^ 2) := by
  let ν := bscMeasure t p p.2.1 p.2.2
  let _ : IsProbabilityMeasure ν := by dsimp [ν, bscMeasure]; infer_instance
  let g (b : ZMod 2) : ℝ := if b ≠ 0 then 1 else 0
  let X (i : Fin t) (z : Fin t → ZMod 2) := g (z i)
  have hind : iIndepFun X ν := iIndepFun_pi (X := fun _ b ↦ g b)
    (fun _ ↦ Measurable.of_discrete.aemeasurable)
  have hm (i : Fin t) : (∫ z, X i z ∂ν) = p := by
    dsimp [ν, bscMeasure, X]; rw [integral_comp_eval Measurable.of_discrete.aestronglyMeasurable,
      integral_bernoulliMeasure]; simp [g]
  have hb := MathlibExt.Probability.HoeffdingBounded.measureReal_avg_sub_ge_le hind
    (fun i ↦ Measurable.of_discrete.aemeasurable) (a := 0) (b := 1)
    (fun i ↦ Filter.Eventually.of_forall fun z ↦ by dsimp [X, g]; split <;> simp)
    (sub_nonneg.mpr hpr.le)
  apply (measureReal_mono (μ := ν) (s₂ := {z | r - p ≤ 1 / (t : ℝ) * ∑ i, X i z -
    1 / (t : ℝ) * ∑ i, ∫ z, X i z ∂ν}) ?_ (measure_ne_top _ _)).trans (by simpa using hb)
  intro z hz
  have hw : (∑ i, X i z) = (hammingNorm z : ℝ) := sum_boole ..
  have hs : r * t < (hammingNorm z : ℝ) := by
    apply lt_of_not_ge; intro h
    exact hz (Hamming.mem_ball.mpr (by rw [hammingDist_zero_left]; exact Nat.le_floor h))
  have ht' : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  change r - p ≤ _
  rw [hw]; simp only [hm, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [one_div, ← div_eq_inv_mul, ← div_eq_inv_mul, mul_div_cancel_left₀ _ ht'.ne']
  linarith [(lt_div_iff₀ ht').mpr hs]

omit [DecidableEq F] in
/-- **Finite BSC reliability at rate one half.** In a field additively labeled by $t>0$ bits,
send the $2t$-bit Wozencraft encoding through independent bit flips of probability $p$. Choose
$p<r\le1/2$ and search the closed ball of error weight at most $\lfloor2tr\rfloor$. One unit has,
for every message, error at most $\exp(-4t(r-p)^2)+2\exp(-t(\ln2-2h(r)))$, with $h$ binary
entropy in nats. The second term decays when $h(r)/\ln2<1/2$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §10.5, Exercise 10.5, p. 196. It asks for exponential BSC
reliability without these constants. The closed-ball decoder and the two finite exponential
terms, using binary entropy in nats, are derived here. -/
theorem exists_bsc_unit (φ : F ≃+ (Fin t → ZMod 2)) (ht : 0 < t) (p : unitInterval) {r : ℝ}
    (hpr : (p : ℝ) < r) (hr : r ≤ 1 / 2) :
    let T := Hamming.ball (0 : Fin (t + t) → ZMod 2) ⌊r * (t + t : ℕ)⌋₊
    ∃ u : Fˣ, ∀ a : F, (bscMeasure (t + t) p p.2.1 p.2.2).real
      {z | decode φ u T (wozencraftEncode φ u a + z) ≠ some a} ≤
        exp (-4 * (r - p) ^ 2 * t) + 2 * exp (-(log 2 - 2 * binEntropy r) * t) := by
  classical
  let T := Hamming.ball (0 : W t) ⌊r * (t + t : ℕ)⌋₊
  let ν := bscMeasure (t + t) p p.2.1 p.2.2
  let _ : IsProbabilityMeasure ν := by dsimp [ν, bscMeasure]; infer_instance
  obtain ⟨u, hu⟩ := (additive_error_bound φ ν T).2
  refine ⟨u, fun a ↦ (hu a).trans (add_le_add ?_ ((min_le_right ..).trans ?_))⟩
  · have h := bsc_tail (t + t) (by omega) p hpr
    exact h.trans_eq (by push_cast; congr 1; ring)
  · have hV : (T.card : ℝ) ≤ exp ((t + t : ℕ) * binEntropy r) := by
      have hw := MathlibExt.InformationTheory.HammingBallVolume.sum_choose_mul_pow_le_exp
        (q := 2) (n := t + t) (by decide) (p.2.1.trans hpr.le) (by norm_num; exact hr)
        (Nat.floor_le (mul_nonneg (p.2.1.trans hpr.le) (Nat.cast_nonneg (t + t))))
      simpa [T, ZMod.card] using hw
    have htwo : (2 : ℝ) ≤ 2 ^ t := by exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) ht
    have hd : 0 < (2 : ℝ) ^ t - 1 := by linarith
    have hpow : exp (-(log 2 - 2 * binEntropy r) * t) =
        exp ((t + t : ℕ) * binEntropy r) / 2 ^ t := by
      rw [show -(log 2 - 2 * binEntropy r) * t = (t + t : ℕ) * binEntropy r - t * log 2 by
        push_cast; ring, exp_sub, exp_nat_mul (log 2), exp_log (by norm_num)]
    rw [hpow, div_le_iff₀ hd]
    refine hV.trans ?_
    field_simp
    linarith only [htwo]

open Filter Topology

/-- **Exponential maximal error at the Wozencraft half-rate threshold.** Fix BSC crossover
$0\le p<1/2$ with binary entropy in bits strictly below $1/2$. There are a radius fraction
$p<r<1/2$, a constant $\gamma>0$, and $N$ depending only on $p$ such that, for each $t\ge N$
and each additive labeling of a finite field by $t$ bits, one multiplier yields $2^t$ distinct
words of length $2t$. For that multiplier the same typical-noise decoder has error at most
$\exp(-\gamma t)$ for every transmitted message. No statement at the threshold or for other
rates is made.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §10.5, Exercise 10.5, p. 196. The exercise asks for a multiplier
and a decoder with error at most 2^(−γt) at every t below the half-rate threshold. Here the
typical-noise decoder gives exp(−γt) for every sufficiently large t and every message. -/
theorem eventually_reliable (p : unitInterval) (hp : (p : ℝ) < 1 / 2)
    (hH : binEntropy p / log 2 < 1 / 2) :
    ∃ r ∈ Set.Ioo (p : ℝ) (1 / 2), ∃ γ : ℝ, 0 < γ ∧ ∃ N : ℕ, ∀ t ≥ N,
      ∀ (F : Type*) [Field F] [Fintype F] [DecidableEq F] (φ : F ≃+ (Fin t → ZMod 2)),
      ∃ u : Fˣ, (univ.image (wozencraftEncode φ u)).card = 2 ^ t ∧ ∀ a : F,
        (bscMeasure (t + t) p p.2.1 p.2.2).real
          {z | decode φ u (Hamming.ball 0 ⌊r * (t + t : ℕ)⌋₊) (wozencraftEncode φ u a + z) ≠ some a}
          ≤ exp (-γ * t) := by
  have h₀ := (div_lt_iff₀ (log_pos one_lt_two)).mp hH
  have hcont := binEntropy_continuous.continuousAt.eventually_lt_const h₀
  obtain ⟨r,hpr,hr,hrH⟩ := ((gt_mem_nhds hp).and hcont).exists_gt
  let c := min (4 * (r - p) ^ 2) (log 2 - 2 * binEntropy r)
  have hc : 0 < c := lt_min (by positivity [sub_pos.mpr hpr]) (by linarith)
  obtain ⟨N,hN⟩ := exists_nat_gt (log 3 / (c / 2))
  refine ⟨r, ⟨hpr,hr⟩, c / 2, half_pos hc, max N 1, fun t ht F _ _ _ φ ↦ ?_⟩
  obtain ⟨u,hu⟩ := exists_bsc_unit φ (lt_of_lt_of_le Nat.zero_lt_one (le_of_max_le_right ht))
    p hpr hr.le
  have hinj : Function.Injective (wozencraftEncode φ u) := fun _ _ h ↦
    ((wozencraftEncode_eq_iff φ).mp h).1
  refine ⟨u, ?_, fun a ↦ (hu a).trans ?_⟩
  · rw [card_image_of_injective _ hinj, card_univ]
    simpa [ZMod.card] using Fintype.card_congr φ.toEquiv
  · have hlen := (div_lt_iff₀ (half_pos hc)).mp
      (hN.trans_le (Nat.cast_le.mpr (le_of_max_le_left ht)))
    have hc₁ : c ≤ 4 * (r - p) ^ 2 := min_le_left ..
    have hc₂ : c ≤ log 2 - 2 * binEntropy r := min_le_right ..
    have e₁ : exp (-4 * (r - p) ^ 2 * t) ≤ exp (-c * t) := exp_le_exp.mpr (by
      nlinarith only [mul_le_mul_of_nonneg_right hc₁ (Nat.cast_nonneg t)])
    have e₂ : exp (-(log 2 - 2 * binEntropy r) * t) ≤ exp (-c * t) := exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hc₂) (Nat.cast_nonneg t))
    have h3 : 3 ≤ exp (t * (c / 2)) := (log_lt_iff_lt_exp (by norm_num)).mp hlen |>.le
    calc _ ≤ 3 * exp (-c * t) := by linarith only [e₁,e₂]
         _ ≤ exp (t * (c / 2)) * exp (-c * t) := mul_le_mul_of_nonneg_right h3 (exp_pos _).le
         _ = _ := by rw [← exp_add]; congr 1; ring

end Cslib.CodingTheory.WozencraftChannelReliability
