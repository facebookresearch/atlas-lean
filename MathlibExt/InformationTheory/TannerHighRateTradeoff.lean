/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# High-rate Tanner design curve

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§11.4, Theorem 11.4.6 and Corollary 11.4.8, pp. 217–218; the book obtains explicit binary Tanner
families and an order lower bound at high rate. Here the ideal entropy design is analyzed to
leading constant, and its guarantees are transferred conditionally to finite encoders, without
constructing expanders. -/

public section

namespace InformationTheory.TannerHighRate

open Real Filter Topology Set

/-- **Redundancy paid for the local distance.**
For $0\le x\le1/2$ the inner rate budget is $1-h_2(x)$, and the Tanner rate bound doubles
its redundancy. Thus the global budget is $2h_2(x)$, converted from Mathlib's entropy in nats.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§11.4, Corollary 11.4.8, pp. 217–218; The corollary uses a binary GV constituent and a Tanner
rate bound of twice the constituent rate minus one. Here the resulting design redundancy is
defined as 2h₂(x), in bits rather than nats. -/
@[expose] noncomputable def budget (x : ℝ) := 2 * binEntropy x / log 2

private lemma budget_mono : StrictMonoOn budget (Icc 0 (1 / 2)) := by
  intro x hx y hy h
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (binEntropy_strictMonoOn
    (by simpa only [one_div] using hx) (by simpa only [one_div] using hy) h) (by norm_num))
    (log_pos one_lt_two)

private lemma ends : budget 0 = 0 ∧ budget (1 / 2) = 2 := by
  constructor
  · simp [budget]
  · rw [budget, one_div, binEntropy_two_inv, mul_div_cancel_right₀ _ (log_pos one_lt_two).ne']

private lemma attained {τ : ℝ} (ht : τ ∈ Icc 0 2) :
    ∃ x ∈ Icc 0 (1 / 2), budget x = τ := by
  apply intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) (f := budget)
    ((continuous_const.mul binEntropy_continuous).div_const _).continuousOn
  rwa [ends.1, ends.2]

/-- **Inner distance selected by the rate budget.**
For redundancy $\tau\in[0,2]$, select the unique $x\in[0,1/2]$ solving $2h_2(x)=\tau$.
Values above one for $\tau$ are included only to cover the whole mathematical branch; the
high-rate regime has $\tau$ positive and approaching zero. Outside $[0,2]$ return zero.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§11.4, Corollary 11.4.8, pp. 217–218; The corollary's proof calibrates the local distance by
binary inverse entropy. Here the increasing-branch inverse of 2h₂ is defined on [0,2], including
a totalization outside that interval; this extended domain is not a claim about positive code
rates. -/
noncomputable def inner (τ : ℝ) :=
  open Classical in if h : τ ∈ Icc 0 2 then (attained h).choose else 0

/-- **Unique feasible optimum for the ideal square.**
For $\tau\in[0,2]$, the selected distance $x$ lies on the increasing branch and spends
exactly $\tau$. It is the unique solution there, and any other branch point $z$ with
$2h_2(z)\le\tau$ has $z^2\le x^2$. This optimality is for the ideal design objective.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§11.4, Corollary 11.4.8, pp. 217–218; The corollary chooses a local distance using the binary
entropy budget. Here uniqueness on [0,1/2] and optimality for maximizing the ideal square under
that budget are proved, not optimality among all Tanner codes. -/
theorem inner_spec {τ : ℝ} (ht : τ ∈ Icc 0 2) :
    inner τ ∈ Icc 0 (1 / 2) ∧ budget (inner τ) = τ ∧
    (∀ z ∈ Icc 0 (1 / 2), budget z = τ → z = inner τ) ∧
    ∀ z ∈ Icc 0 (1 / 2), budget z ≤ τ → z ^ 2 ≤ (inner τ) ^ 2 := by
  obtain ⟨hm, hv⟩ := (attained ht).choose_spec
  rw [inner, dite_eq_left ht]
  exact ⟨hm, hv, fun z hz h ↦ budget_mono.injOn hz hm (h.trans hv.symm),
    fun z hz h ↦ pow_le_pow_left₀ hz.1 ((budget_mono.le_iff_le hz hm).mp (h.trans_eq hv.symm)) _⟩

/-- **Calibration at a specified component distance.**
For every $0\le z\le1/2$, the doubled entropy budget belongs to $[0,2]$ and its selected
inner distance is precisely $z$. This provides testable design points without a numerical
entropy inversion, including the two ends of the domain.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§11.4, Corollary 11.4.8, pp. 217–218; The corollary uses the entropy calibration in its
high-rate argument. Here the inverse is proved to return exactly z at budget 2h₂(z) throughout
[0,1/2], including both endpoints. -/
theorem inner_budget {z : ℝ} (hz : z ∈ Icc 0 (1 / 2)) :
    budget z ∈ Icc 0 2 ∧ inner (budget z) = z := by
  have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have ht : budget z ∈ Icc 0 2 := ⟨ends.1 ▸ budget_mono.monotoneOn ⟨le_rfl, h0⟩ hz hz.1,
    ends.2 ▸ budget_mono.monotoneOn hz ⟨h0, le_rfl⟩ hz.2⟩
  exact ⟨ht, ((inner_spec ht).2.2.1 z hz rfl).symm⟩

private lemma near {a : ℝ} (ha : 0 < a) : ∀ᶠ x : ℝ in 𝓝[>] 0, x ∈ Ioo 0 a :=
  (show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x from self_mem_nhdsWithin).and
    ((eventually_lt_nhds ha).filter_mono nhdsWithin_le_nhds)

private lemma inner_small : Tendsto inner (𝓝[>] 0) (𝓝[>] 0) := by
  have hpos : ∀ᶠ τ : ℝ in 𝓝[>] 0, 0 < inner τ := by
    filter_upwards [near (by norm_num : (0 : ℝ) < 2)] with τ ht
    obtain ⟨hm, hv, _⟩ := inner_spec ⟨ht.1.le, ht.2.le⟩
    apply (budget_mono.lt_iff_lt (show (0 : ℝ) ∈ Icc 0 (1 / 2) by constructor <;> norm_num) hm).mp
    rw [ends.1, hv]; exact ht.1
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_order.mpr ⟨?_, ?_⟩, hpos⟩
  · intro a ha; filter_upwards [hpos] with τ hτ using ha.trans hτ
  · intro a ha
    let z := min a (1 / 2)
    have hz : z ∈ Ioc 0 (1 / 2) := ⟨lt_min ha (by norm_num), min_le_right ..⟩
    have hb : 0 < budget z := div_pos (mul_pos (by norm_num) (binEntropy_pos hz.1
      (by linarith [hz.2]))) (log_pos one_lt_two)
    filter_upwards [near hb, near (by norm_num : (0 : ℝ) < 2)] with τ hτ ht
    obtain ⟨hm, hv, _⟩ := inner_spec ⟨ht.1.le, ht.2.le⟩
    apply lt_of_lt_of_le _ (min_le_left a (1 / 2))
    apply (budget_mono.lt_iff_lt hm ⟨hz.1.le, hz.2⟩).mp
    rw [hv]; exact hτ.2

private noncomputable abbrev ell (x : ℝ) := -log x
private noncomputable abbrev ratio (x : ℝ) := budget x / (x * ell x)
private lemma ell_top : Tendsto ell (𝓝[>] 0) atTop := Filter.tendsto_neg_atTop_iff.mpr
  tendsto_log_nhdsGT_zero

private lemma ratio_limit : Tendsto ratio (𝓝[>] 0) (𝓝 (2 / log 2)) := by
  let err (x : ℝ) := negMulLog (1 - x) / (x * ell x)
  have herr : Tendsto err (𝓝[>] 0) (𝓝 0) := by
    have hlim := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop ell_top
    apply squeeze_zero' _ _ hlim
    · filter_upwards [near zero_lt_one] with x hx
      exact div_nonneg (negMulLog_nonneg (by linarith [hx.2]) (by linarith [hx.1]))
        (mul_nonneg hx.1.le (neg_nonneg.mpr (log_nonpos hx.1.le hx.2.le)))
    · filter_upwards [near zero_lt_one] with x hx
      have hy := sub_pos.mpr hx.2
      have hl : 0 < ell x := neg_pos.mpr (log_neg hx.1 hx.2)
      have h := log_le_sub_one_of_pos (inv_pos.mpr hy)
      rw [log_inv] at h
      have hh := mul_le_mul_of_nonneg_left h hy.le
      have he : (1 - x) * (1 - x)⁻¹ = 1 := mul_inv_cancel₀ hy.ne'
      have hu : negMulLog (1 - x) ≤ x := by dsimp [negMulLog]; nlinarith only [hh, he]
      change negMulLog (1 - x) / (x * ell x) ≤ 1 / ell x
      rw [div_le_div_iff₀ (mul_pos hx.1 hl) hl]
      nlinarith only [mul_le_mul_of_nonneg_right hu hl.le]
  have h := ((tendsto_const_nhds (x := (1 : ℝ))).add herr).const_mul (2 / log 2)
  simp only [add_zero, mul_one] at h
  apply h.congr'; filter_upwards [near zero_lt_one] with x hx
  have hl := (log_neg hx.1 hx.2).ne
  dsimp [err, ratio, ell, budget]; rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog_def]
  field_simp [hx.1.ne', hl,(log_pos one_lt_two).ne']; ring

private lemma param_limit : Tendsto (fun x ↦ x * log (1 / budget x) / budget x)
    (𝓝[>] 0) (𝓝 (log 2 / 2)) := by
  let a := 2 / log 2
  have ha : 0 < a := div_pos (by norm_num) (log_pos one_lt_two)
  have h₁ : Tendsto (fun x ↦ log (ell x) / ell x) (𝓝[>] 0) (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ell_top
  have h₂ := (ratio_limit.log ha.ne').div_atTop ell_top
  have hnum := ((tendsto_const_nhds (x := (1 : ℝ))).sub h₁).sub h₂
  have h := hnum.div ratio_limit ha.ne'
  simp only [sub_zero, one_div, inv_div] at h
  apply h.congr'; filter_upwards [near zero_lt_one] with x hx
  have hl : 0 < ell x := neg_pos.mpr (log_neg hx.1 hx.2)
  have hb : 0 < budget x := div_pos (mul_pos (by norm_num) (binEntropy_pos hx.1 hx.2))
    (log_pos one_lt_two)
  have hr : 0 < ratio x := div_pos hb (mul_pos hx.1 hl)
  have he : x * ell x * ratio x = budget x := by
    exact mul_div_cancel₀ _ (mul_pos hx.1 hl).ne'
  have hlog := congrArg log he
  rw [log_mul (mul_pos hx.1 hl).ne' hr.ne', log_mul hx.1.ne' hl.ne'] at hlog
  change (1 - log (ell x) / ell x - log (ratio x) / ell x) / ratio x =
    x * log (1 / budget x) / budget x
  rw [one_div, log_inv]
  have hL : log x = -ell x := by simp [ell]
  rw [hL] at hlog
  have heq : 1 - log (ell x) / ell x - log (ratio x) / ell x = -log (budget x) / ell x := by
    apply (eq_div_iff hl.ne').mpr
    rw [sub_mul, sub_mul, one_mul, div_mul_cancel₀ _ hl.ne', div_mul_cancel₀ _ hl.ne']
    linarith only [hlog]
  rw [heq, div_div]; apply (div_eq_div_iff (mul_pos hl hr).ne' hb.ne').mpr
  rw [← he]; ring

/-- **Asymptotic scale of the selected local distance.**
As $\tau$ decreases to zero through positive values, the calibrated $x$ satisfies
$x\ln(1/\tau)/\tau\to(\ln 2)/2$. The logarithm in the rescaling is natural, while the
redundancy budget uses bits; changing just one of these conventions changes the coefficient.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§11.4, Corollary 11.4.8, pp. 217–218; The corollary derives an order bound using inverse binary
entropy. Here the local design parameter satisfies x ln(1/τ)/τ→(ln 2)/2 for τ↓0; the limit and
its constant use natural-log scaling and bit entropy. -/
theorem inner_limit : Tendsto (fun τ ↦ inner τ * log (1 / τ) / τ) (𝓝[>] 0) (𝓝 (log 2 / 2)) := by
  apply (param_limit.comp inner_small).congr'
  filter_upwards [near (by norm_num : (0 : ℝ) < 2)] with τ ht
  simp only [Function.comp_apply, (inner_spec ⟨ht.1.le, ht.2.le⟩).2.1]

/-- **Sharp leading term of the ideal Tanner design.**
The ideal distance $x(\tau)^2$, with spectral error set to zero, multiplied by
$\ln^2(1/\tau)/\tau^2$ tends to $(\ln 2)^2/4$ as $\tau\downarrow0$. This concerns the
optimized design square, not an upper bound on achievable code distances.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§11.4, Corollary 11.4.8, pp. 217–218; The corollary states a lower bound of order τ²/log²(1/τ)
for the achieved distance. Here the ideal square x² has scaled limit (ln 2)²/4 with natural
logarithms; this is a constant for the design expression, not for actual optimal code distance.
-/
theorem square_limit : Tendsto (fun τ ↦ (inner τ) ^ 2 * (log (1 / τ)) ^ 2 / τ ^ 2) (𝓝[>] 0)
    (𝓝 ((log 2) ^ 2 / 4)) := by
  simpa only [div_pow, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] using inner_limit.pow 2

/-- **Distance budget after the spectral deduction.**
At redundancy $\tau\in[0,2]$ and normalized spectral error $s=\lambda/d$, the design
guarantees $x^2-xs$ with $x$ the selected inner distance. A negative value is an uninformative
lower bound, not a negative code distance.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§11.4, Theorem 11.4.6 and Corollary 11.4.8, pp. 216–218; the theorem bounds relative distance by
δ₀(δ₀−λ/d) from below for its double-cover Tanner construction. Here that expression is
evaluated at the calibrated x and normalized spectral error s=λ/d. -/
@[expose] noncomputable def design (τ s : ℝ) := (inner τ) ^ 2 - inner τ * s

/-- **Spectral tolerance for the distance target.**
For $0\le\tau\le2$, let $x$ be the calibrated local distance. If $xs\le\varepsilon$ then
spectral error $s$ leaves distance at least $x^2-\varepsilon$. In particular $s\le x/2$
retains at least half the ideal distance, including the zero-distance endpoint.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§11.4, Corollary 11.4.8, pp. 217–218; The proof chooses λ/d small enough that the spectral
distance deduction is at most ε. Here xs≤ε gives that finite deduction and s≤x/2 retains at
least half of x². -/
theorem spectral_slack {τ s : ℝ} (ht : τ ∈ Icc 0 2) :
    (∀ ε, inner τ * s ≤ ε → (inner τ) ^ 2 - ε ≤ design τ s) ∧
    (s ≤ inner τ / 2 → (inner τ) ^ 2 / 2 ≤ design τ s) := by
  refine ⟨fun _ h ↦ sub_le_sub_left h _, fun h ↦ ?_⟩
  unfold design; nlinarith only [mul_le_mul_of_nonneg_left h (inner_spec ht).1.1]

/-- **Leading coefficient with varying spectral error.**
If the normalized spectral error $s(\tau)$ divided by $x(\tau)$ tends to $a$ as
$\tau\downarrow0$, the scaled distance budget tends to $(1-a)(\ln2)^2/4$. The formula is
useful for $0\le a<1$; negligible spectral error recovers the full ideal coefficient.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§11.4, Corollary 11.4.8, pp. 217–218; The corollary gives an order guarantee for the high-rate
Tanner construction. Here if s/x→a as τ↓0, the natural-log-scaled design expression tends to
(1−a)(ln 2)²/4; no such exact limit for a graph family is attributed to the book. -/
theorem design_limit {s : ℝ → ℝ} {a : ℝ} (hs : Tendsto (fun τ ↦ s τ / inner τ) (𝓝[>] 0) (𝓝 a)) :
    Tendsto (fun τ ↦ design τ (s τ) * (log (1 / τ)) ^ 2 / τ ^ 2) (𝓝[>] 0)
      (𝓝 ((1 - a) * ((log 2) ^ 2 / 4))) := by
  apply (((tendsto_const_nhds (x := (1 : ℝ))).sub hs).mul square_limit).congr'
  have hp := (tendsto_nhdsWithin_iff.mp inner_small).2
  filter_upwards [hp] with τ hτ
  have hx : inner τ ≠ 0 := ne_of_gt hτ
  change (1 - s τ / inner τ) * ((inner τ) ^ 2 * (log (1 / τ)) ^ 2 / τ ^ 2) = _
  unfold design; rw [← mul_div_assoc, ← mul_assoc]
  congr 2; field_simp

/-- **Leading distance coefficient at half-square tolerance.**
At the choice $s=x(\tau)/2$ the ideal square loses exactly half its value. Thus the scaled
spectral design budget tends to $(\ln 2)^2/8$ as $\tau$ decreases to zero, with no assertion
that a graph realizes equality in its spectral bound.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§11.4, Corollary 11.4.8, pp. 217–218; The corollary's proof allows a loss of half the target
design distance. Here setting s=x/2 gives the precise natural-log-scaled limit (ln 2)²/8 for the
budget, without asserting a graph achieves spectral equality. -/
theorem half_limit : Tendsto (fun τ ↦ design τ (inner τ / 2) * (log (1 / τ)) ^ 2 / τ ^ 2)
    (𝓝[>] 0) (𝓝 ((log 2) ^ 2 / 8)) := by
  convert square_limit.div_const 2 using 1
  · funext τ; dsimp [design]; ring
  · congr 1; ring

/-- **Explicit high-rate lower distance bound.**
For all sufficiently small positive $\tau$, every spectral error $s\le x(\tau)/2$ yields
a distance budget at least $((\ln2)^2/16)\tau^2/\ln^2(1/\tau)$. The constant is positive
and independent of $s$ and $\tau$; it leaves room below the limiting half-square coefficient.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§11.4, Corollary 11.4.8, pp. 217–218; The corollary supplies the Ω order as redundancy goes to
zero. Here all sufficiently small positive τ and all s≤x/2 admit the explicit uniform
coefficient (ln 2)²/16 with natural logarithms. -/
theorem eventually_distance : ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ s ≤ inner τ / 2,
    ((log 2) ^ 2 / 16) * τ ^ 2 / (log (1 / τ)) ^ 2 ≤ design τ s := by
  have hc : (log 2) ^ 2 / 8 < (log 2) ^ 2 / 4 := by nlinarith [sq_pos_of_pos (log_pos one_lt_two)]
  filter_upwards [near zero_lt_one, square_limit.eventually_const_lt hc] with τ ht h s hs
  have hl : 0 < log (1 / τ) := log_pos ((lt_div_iff₀ ht.1).mpr (by linarith [ht.2]))
  have hh := (lt_div_iff₀ (sq_pos_of_pos ht.1)).mp h
  apply le_trans _ ((spectral_slack ⟨ht.1.le, by linarith [ht.2]⟩).2 hs)
  apply (div_le_iff₀ (sq_pos_of_pos hl)).mpr; linarith only [hh]

/-- **Transfer to the rate and Hamming distances of a finite encoder.**
Let $E$ map $k$ binary message bits to $N>0$ encoded bits. Suppose the constituent rate and
distance $(\rho,z)$ satisfy $\rho\ge1-h_2(x)$ and $z\ge x$, with $x=x(\tau)$, $0<\tau\le1$.
Assume the Tanner guarantees for this encoder: rate at least $2\rho-1$ and every distinct
pair has relative distance at least $z^2-zs$. For spectral error $0\le s\le x/2$, the encoder
is injective, has rate at least $1-\tau$, and all distinct inputs have relative output distance
at least $x^2/2$. The graph and constituent guarantees are hypotheses, not constructions.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§11.4, Theorem 11.4.6 and Corollary 11.4.8, pp. 216–218; the theorem gives finite rate and
distance bounds for its spectral Tanner construction and the corollary derives a family. Here
those bounds and constituent parameters are assumed for a given encoder; injectivity, rate at
least 1−τ and distance at least x²/2 follow for 0≤s≤x/2. -/
theorem encoder_transfer {k N : ℕ} (E : (Fin k → Bool) → Fin N → Bool) (hN : 0 < N)
    {τ ρ z s : ℝ} (ht : τ ∈ Ioc 0 1) (hr : 1 - binEntropy (inner τ) / log 2 ≤ ρ)
    (hz : inner τ ≤ z) (hs : s ∈ Icc 0 (inner τ / 2)) (hR : 2 * ρ - 1 ≤ (k : ℝ) / N)
    (hD : ∀ u v, u ≠ v → z ^ 2 - z * s ≤ (hammingDist (E u) (E v) : ℝ) / N) :
    Function.Injective E ∧ 1 - τ ≤ (k : ℝ) / N ∧
      ∀ u v, u ≠ v → (inner τ) ^ 2 / 2 ≤ (hammingDist (E u) (E v) : ℝ) / N := by
  have hτ : τ ∈ Icc 0 2 := ⟨ht.1.le, by linarith [ht.2]⟩
  obtain ⟨hm, hv, _⟩ := inner_spec hτ
  have hx : 0 < inner τ := hm.1.lt_of_ne (by intro h; rw [← h, ends.1] at hv; linarith [ht.1])
  have hcoef : 0 ≤ z + inner τ - s := by linarith [hs.2]
  have hpair (u v) (hne : u ≠ v) : (inner τ) ^ 2 / 2 ≤ (hammingDist (E u) (E v) : ℝ) / N := by
    apply ((spectral_slack hτ).2 hs.2).trans
    apply le_trans _ (hD u v hne); unfold design
    nlinarith only [mul_nonneg (sub_nonneg.mpr hz) hcoef]
  refine ⟨?_, ?_, hpair⟩
  · intro u v he; by_contra hn
    have hnN : (0 : ℝ) < N := by exact_mod_cast hN
    have h := (le_div_iff₀ hnN).mp (hpair u v hn)
    rw [he] at h; simp only [hammingDist_self, Nat.cast_zero] at h
    nlinarith only [h, mul_pos (sq_pos_of_pos hx) hnN]
  · unfold budget at hv; rw [mul_div_assoc] at hv; linarith

end InformationTheory.TannerHighRate
