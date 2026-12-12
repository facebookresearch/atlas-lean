/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.HammingBallVolume

/-!
# One-level Zyablov objective over growing alphabets

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§10.5, Exercise 10.12(4), p. 198, asks for large-q upper and lower envelopes for the Zyablov
rate. Here the zero-slack one-level objective is optimized in the inner distance; its uniform
limit is computed, not an explicit code constructed. -/

public section

namespace InformationTheory.LargeAlphabetZyablov

open Real Set Filter Topology

/-- **Limiting Singleton product.**
At target relative distance $0\le\delta\le1$ and inner distance $\delta\le x\le1$, take inner
rate $1-x$ and outer rate $1-\delta/x$. At $x=\delta=0$ take their product to be one; this
agrees with the limit along positive $x$ at fixed zero target.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§10.5, Exercise 10.12(4), p. 198, asks for bounds assuming inverse entropy is close to the
Singleton line. Here replacing H_q(x) by x defines the limiting product, with value one at
x=δ=0. -/
@[expose] noncomputable def singletonProduct (δ x : ℝ) := (1 - x) * (1 - δ / x)

/-- **Loss from a nonoptimal inner distance.**
For a nonnegative target $\delta$ and a positive trial distance $x$, the gap from
$(1-\sqrt\delta)^2$ to the Singleton product is $(x-\sqrt\delta)^2/x$. In particular, the
gap is never negative and it vanishes precisely at the positive optimizer.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§10.5, Exercise 10.12(4), p. 198, asks for a rate envelope. Here the exact deficit (x−√δ)²/x for
x>0 identifies the limiting optimizer; this identity is not given in the exercise. -/
theorem square_gap {δ x : ℝ} (hδ : 0 ≤ δ) (hx : 0 < x) :
    (1 - √δ) ^ 2 - singletonProduct δ x = (x - √δ) ^ 2 / x := by
  unfold singletonProduct; field_simp; nlinarith [Real.sq_sqrt hδ,
    congrArg (fun u : ℝ ↦ u * x) (Real.sq_sqrt hδ)]

private theorem sqrt_mem {δ : ℝ} (h : δ ∈ Icc 0 1) : √δ ∈ Icc δ 1 := by
  have hle := sqrt_le_one.mpr h.2
  exact ⟨by nlinarith [mul_nonneg (sqrt_nonneg δ) (sub_nonneg.mpr hle), sq_sqrt h.1], hle⟩

private theorem at_root {δ : ℝ} (hδ : 0 ≤ δ) : singletonProduct δ (√δ) = (1 - √δ) ^ 2 := by
  rcases hδ.eq_or_lt with rfl | h
  · norm_num [singletonProduct]
  · have hg := square_gap hδ (sqrt_pos.mpr h); simpa using (sub_eq_zero.mp (by simpa using hg)).symm

private theorem singleton_le {δ x : ℝ} (hδ : 0 ≤ δ) (hx : x ∈ Icc δ 1) :
    singletonProduct δ x ≤ (1 - √δ) ^ 2 := by
  rcases (hδ.trans hx.1).eq_or_lt with he | hp
  · subst x; have hd := le_antisymm hx.1 hδ; subst δ; norm_num [singletonProduct]
  · linarith [square_gap hδ hp, div_nonneg (sq_nonneg (x - √δ)) hp.le]

/-- **Attained optimum including endpoint distances.**
For every $0\le\delta\le1$, the largest value of $(1-x)(1-\delta/x)$ over $x\in[\delta,1]$
is $(1-\sqrt\delta)^2$, realized by $x=\sqrt\delta$. Both the zero-distance and unit-distance
cases are included, and no positive-distance division is used at the zero endpoint.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§10.5, Exercise 10.12(4), p. 198, asks for inequalities rather than the optimizer. Here the
limiting product attains (1−√δ)² at √δ, including δ=0 and δ=1 with the stated endpoint
convention. -/
theorem singleton_optimum {δ : ℝ} (hδ : δ ∈ Icc 0 1) :
    √δ ∈ Icc δ 1 ∧ singletonProduct δ (√δ) = (1 - √δ) ^ 2 ∧
      sSup (singletonProduct δ '' Icc δ 1) = (1 - √δ) ^ 2 := by
  refine ⟨sqrt_mem hδ, at_root hδ.1, IsGreatest.csSup_eq ⟨⟨_, sqrt_mem hδ, at_root hδ.1⟩, ?_⟩⟩
  rintro _ ⟨x, hx, rfl⟩; exact singleton_le hδ.1 hx

/-- **Alphabet-normalized rate objective.**
For alphabet size $q\ge2$, target $\delta\ge0$, and inner distance $x$ on the increasing
entropy branch with $\delta\le x\le1-1/q$, the inner rate is $1-H_q(x)$ and the outer rate
is $1-\delta/x$. Here $H_q(x)$ is Mathlib's entropy in nats divided by $\ln q$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§10.5, Exercise 10.12(4), p. 198, referring to §10.2, Theorem 10.2.1, p. 192: the theorem gives
explicit codes over prime-power alphabets with positive slack. Here the zero-slack analytic
objective is parametrized by distance on the increasing branch, with H_q measured in nats
divided by ln q. -/
@[expose] noncomputable def rateAt (q : ℕ) (δ x : ℝ) := (1 - qaryEntropy q x / log q) * (1 - δ / x)

/-- **Optimized one-level expression.**
For $q\ge2$ and $0\le\delta\le1$, optimize the product of inner and outer rates with the
actual $q$-ary entropy over the closed increasing branch $\delta\le x\le1-1/q$. Always
include zero as an available rate, in particular when the feasible interval is empty.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§10.5, Exercise 10.12(4), p. 198, asks about the large-alphabet Zyablov rate. Here its analytic
supremum uses integer q≥2, the closed increasing entropy branch, and an optional zero rate for
an empty feasible domain. -/
@[expose] noncomputable def optimum (q : ℕ) (δ : ℝ) : ℝ :=
  sSup (insert 0 (rateAt q δ '' Icc δ (1 - 1 / (q : ℝ))))

/-- **Entropy gap on the increasing branch.**
For every integer $q\ge2$ and $0\le x\le1-1/q$, the normalized entropy $H_q(x)$ lies
between $x$ and $x+\ln 2/\ln q$. The bound is independent of the trial distance.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§10.5, Exercise 10.12(4), p. 198, assumes q large enough that inverse q-ary entropy approximates
1−R. Here the forward normalized entropy is bounded uniformly between x and x+ln(2)/ln(q) on its
increasing branch. -/
theorem entropy_gap {q : ℕ} (hq : 2 ≤ q) {x : ℝ} (hx : x ∈ Icc 0 (1 - 1 / (q : ℝ))) :
    x ≤ qaryEntropy q x / log q ∧ qaryEntropy q x / log q ≤ x + log 2 / log q := by
  have hQ : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hqp : (0 : ℝ) < q := by linarith
  have hlog : 0 < log (q : ℝ) := log_pos (by linarith)
  have hq1 : 0 < (q : ℝ) - 1 := by linarith
  have hxx : x ≤ 1 := hx.2.trans (by have := one_div_nonneg.mpr hqp.le; linarith)
  have hcomp := MathlibExt.InformationTheory.HammingBallVolume.qaryEntropy_eq q x
  constructor
  · rcases hx.1.eq_or_lt with rfl | hp
    · simp
    · rw [le_div_iff₀ hlog, hcomp]
      have hrat : (q : ℝ) ≤ (q - 1) / x := by
        rw [le_div_iff₀ hp]
        have h := mul_le_mul_of_nonneg_right hx.2 hqp.le
        have he : (1 / (q : ℝ)) * q = 1 := div_mul_cancel₀ _ hqp.ne'
        nlinarith only [h, he]
      have hl := log_le_log hqp hrat
      rw [log_div hq1.ne' hp.ne'] at hl
      have hc : log (1 - x) ≤ 0 := log_nonpos (sub_nonneg.mpr hxx) (by linarith [hx.1])
      nlinarith only [mul_le_mul_of_nonneg_left hl hp.le,
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hxx) hc]
  · rw [div_le_iff₀ hlog, add_mul, div_mul_cancel₀ _ hlog.ne']
    have hbin := binEntropy_le_log_two (p := x)
    rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub] at hbin
    simp only [negMulLog] at hbin
    have hmono := mul_le_mul_of_nonneg_left (log_le_log hq1 (by linarith : (q : ℝ) - 1 ≤ q)) hx.1
    linarith only [hcomp, hbin, hmono]

private theorem feasible_le {q : ℕ} (hq : 2 ≤ q) {δ x : ℝ} (hδ : 0 ≤ δ)
    (hx : x ∈ Icc δ (1 - 1 / (q : ℝ))) : rateAt q δ x ≤ (1 - √δ) ^ 2 := by
  have hx0 := hδ.trans hx.1
  have hq0 : (0 : ℝ) ≤ 1 / (q : ℝ) := by positivity
  have he := (entropy_gap hq ⟨hx0, hx.2⟩).1
  have ho : 0 ≤ 1 - δ / x := by
    rcases hx0.eq_or_lt with rfl | hp
    · simp
    · exact sub_nonneg.mpr ((div_le_one hp).mpr hx.1)
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left he 1) ho).trans
    (singleton_le hδ ⟨hx.1, by linarith [hx.2]⟩)

private theorem bounds_aux {q : ℕ} (hq : 2 ≤ q) {δ : ℝ} (hδ : δ ∈ Icc 0 1) :
    let S := insert 0 (rateAt q δ '' Icc δ (1 - 1 / (q : ℝ)))
    0 ∈ S ∧ BddAbove S ∧ sSup S ≤ (1 - √δ) ^ 2 := by
  intro S
  have hub : ∀ r ∈ S, r ≤ (1 - √δ) ^ 2 := by
    rintro _ (rfl | ⟨x, hx, rfl⟩)
    · exact sq_nonneg _
    · exact feasible_le hq hδ.1 hx
  exact ⟨Or.inl rfl, ⟨_, hub⟩, csSup_le ⟨0, Or.inl rfl⟩ hub⟩

/-- **Finite-alphabet square-root witness.**
For $q\ge2$ and $0\le\delta\le1$ such that $\sqrt\delta\le1-1/q$, the square-root distance
is feasible. Its actual entropy-based rate is within $\ln 2/\ln q$ below $(1-\sqrt\delta)^2$.
The optimized rate is no smaller than this witness and no larger than the limiting optimum.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§10.5, Exercise 10.12(4), p. 198, asks for bounds on the optimized rate. Here a feasible trial
x=√δ gives a deficit at most ln(2)/ln(q) for finite q; no optimality of that trial at finite q
is assumed. -/
theorem sqrt_witness {q : ℕ} (hq : 2 ≤ q) {δ : ℝ} (hδ : δ ∈ Icc 0 1)
    (hx : √δ ≤ 1 - 1 / (q : ℝ)) :
    (1 - √δ) ^ 2 - log 2 / log q ≤ rateAt q δ (√δ) ∧ rateAt q δ (√δ) ≤ optimum q δ ∧
      optimum q δ ≤ (1 - √δ) ^ 2 := by
  have x0 := sqrt_nonneg δ
  have hm := sqrt_mem hδ
  have he := (entropy_gap hq ⟨x0, hx⟩).2
  have ho : 0 ≤ 1 - δ / √δ := by
    rcases hδ.1.eq_or_lt with rfl | hp
    · norm_num
    · exact sub_nonneg.mpr ((div_le_one (sqrt_pos.mpr hp)).mpr hm.1)
  have ho1 : 1 - δ / √δ ≤ 1 := by linarith [div_nonneg hδ.1 x0]
  have hg : 0 ≤ log 2 / log (q : ℝ) := div_nonneg (log_pos one_lt_two).le
    (log_nonneg (by exact_mod_cast (by omega : 1 ≤ q)))
  obtain ⟨_, hb, hub⟩ := bounds_aux hq hδ
  refine ⟨?_, le_csSup hb (Or.inr ⟨_, ⟨hm.1, hx⟩, rfl⟩), hub⟩
  rw [← at_root hδ.1, rateAt, singletonProduct]
  nlinarith only [mul_le_mul_of_nonneg_right he ho, mul_le_mul_of_nonneg_left ho1 hg]

/-- **Zero rate outside the admissible distance range.**
For alphabet size $q\ge2$, if the target $\delta$ exceeds $1-1/q$, the admissible interval for the
inner distance is empty and the zero-rate convention gives $R_q(\delta)=0$. The condition $q\ge2$
matches the surrounding statements; this one does not use it.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§10.5, Exercise 10.12(4), p. 198, asks for large-q bounds; the empty-interval value zero is a
convention of the finite objective here. Its proof does not use the stated q≥2 hypothesis. -/
theorem optimum_empty {q : ℕ} (_hq : 2 ≤ q) {δ : ℝ} (h : 1 - 1 / (q : ℝ) < δ) :
    optimum q δ = 0 := by
  rw [optimum, Set.Icc_eq_empty_of_lt h]; simp

/-- **The feasible supremum needs no artificial rate.**
For $q\ge2$ and $0\le\delta\le1-1/q$, the optimized expression equals the supremum taken
only over the trials $\delta\le x\le1-1/q$. Adding the optional zero rate does not affect the
answer, even when the target or the admissible interval is degenerate.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§10.5, Exercise 10.12(4), p. 198, concerns the rate envelope, not conventions for suprema. Here
on the nonempty feasible interval the added zero rate is shown not to change the supremum,
including degenerate endpoints. -/
theorem optimum_eq_feasible {q : ℕ} (hq : 2 ≤ q) {δ : ℝ} (hδ : δ ∈ Icc 0 (1 - 1 / (q : ℝ))) :
    optimum q δ = sSup (rateAt q δ '' Icc δ (1 - 1 / (q : ℝ))) := by
  let S := rateAt q δ '' Icc δ (1 - 1 / (q : ℝ))
  have hb : BddAbove S := ⟨_, fun _ ⟨x, hx, h⟩ ↦ h ▸ feasible_le hq hδ.1 hx⟩
  have hm : rateAt q δ δ ∈ S := ⟨_, ⟨le_rfl, hδ.2⟩, rfl⟩
  have hlo : 0 ≤ rateAt q δ δ := by by_cases hd : δ = 0 <;> simp [rateAt, hd]
  exact (csSup_insert hb ⟨_, hm⟩).trans (max_eq_right (hlo.trans (le_csSup hb hm)))

private theorem branch_tail {q : ℕ} (hq : 2 ≤ q) : (1 / (q : ℝ)) ^ 2 ≤ log 2 / log q := by
  have hQ : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hpos : (0 : ℝ) < q := by linarith
  have hlog : (1 / 2 : ℝ) ≤ log 2 := by
    have h := log_le_sub_one_of_pos (show (0 : ℝ) < 2⁻¹ by norm_num)
    rw [log_inv] at h; linarith
  rw [one_div_pow, div_le_div_iff₀ (sq_pos_of_pos hpos) (log_pos (by linarith))]
  nlinarith only [log_le_sub_one_of_pos hpos, mul_le_mul_of_nonneg_right hlog (sq_nonneg (q : ℝ)),
    mul_nonneg hpos.le (sub_nonneg.mpr hQ)]

/-- **Uniform finite-alphabet approximation.**
For all integers $q\ge2$ and all target distances $\delta\in[0,1]$, the optimized normalized
$q$-ary rate differs from $(1-\sqrt\delta)^2$ by a nonnegative deficit of at most
$\ln 2/\ln q$. If the square-root witness is above the admissible branch, the target value
itself is at most $1/q^2$, so no infeasible parameter is used.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§10.5, Exercise 10.12(4), p. 198, asks for 1−2√δ−ε≤R_Z≤1−√δ for sufficiently large q. Here the
deficit from (1−√δ)² is between zero and ln(2)/ln(q) at every q≥2 and δ∈[0,1], including when √δ
is infeasible. -/
theorem finite_bounds {q : ℕ} (hq : 2 ≤ q) {δ : ℝ} (hδ : δ ∈ Icc 0 1) :
    (1 - √δ) ^ 2 - log 2 / log q ≤ optimum q δ ∧ optimum q δ ≤ (1 - √δ) ^ 2 := by
  obtain ⟨hz, hb, hub⟩ := bounds_aux hq hδ
  refine ⟨?_, hub⟩
  by_cases h : √δ ≤ 1 - 1 / (q : ℝ)
  · obtain ⟨h₁, h₂, _⟩ := sqrt_witness hq hδ h; exact h₁.trans h₂
  · have hsmall : (1 - √δ) ^ 2 ≤ (1 / (q : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (sub_nonneg.mpr (sqrt_mem hδ).2) (by linarith) _
    exact (sub_nonpos.mpr (hsmall.trans (branch_tail hq))).trans (le_csSup hb hz)

private theorem gap_tendsto : Tendsto (fun q : ℕ ↦ log 2 / log q) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

/-- **Uniform convergence of the optimized rates.**
As the integer alphabet size grows, the actual $q$-ary entropy objective, optimized over its
admissible distance interval, converges uniformly in $\delta\in[0,1]$ to $(1-\sqrt\delta)^2$.
The assertion is about the supremum of one-level rates, not a code-existence theorem.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§10.5, Exercise 10.12(4), p. 198, asks for a large-q envelope; here the zero-slack objectives
converge uniformly in δ to (1−√δ)² over integer q→∞. This is an analytic statement, not code
existence or construction. -/
theorem uniform_limit : TendstoUniformlyOn optimum (fun δ ↦ (1 - √δ) ^ 2) atTop (Icc 0 1) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε he
  filter_upwards [eventually_ge_atTop 2, gap_tendsto.eventually_lt_const he] with q hq hg δ hδ
  obtain ⟨hl, hu⟩ := finite_bounds hq hδ
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu)]
  linarith

/-- **Pointwise large-alphabet limit.**
For each fixed $0\le\delta\le1$, the supremum of the $q$-ary one-level rate tends to
$(1-\sqrt\delta)^2$ as $q$ tends to infinity. This includes the cases $\delta=0$ and $\delta=1$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§10.5, Exercise 10.12(4), p. 198, asks for large-alphabet rate bounds. Here for each fixed
δ∈[0,1] the exact limit of the analytic supremum is proved, including both endpoints. -/
theorem optimum_tendsto {δ : ℝ} (hδ : δ ∈ Icc 0 1) :
    Tendsto (fun q : ℕ ↦ optimum q δ) atTop (𝓝 ((1 - √δ) ^ 2)) := uniform_limit.tendsto_at hδ

/-- **Large-alphabet bounds with prescribed tolerance.**
Given any $\varepsilon>0$, all sufficiently large alphabets simultaneously satisfy
$1-2\sqrt\delta-\varepsilon\le R_q(\delta)\le1-\sqrt\delta$ at every $\delta\in[0,1]$,
where $R_q$ denotes the optimized entropy expression. These inequalities are weaker than the
uniform approximation to $(1-\sqrt\delta)^2$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§10.5, Exercise 10.12(4), p. 198, asks for the envelope under an inverse-entropy approximation.
Here the stated weaker envelope follows simultaneously for all δ∈[0,1] from a quantitative
uniform estimate, for each ε>0 and all sufficiently large integer q. -/
theorem eventual_envelope {ε : ℝ} (he : 0 < ε) : ∀ᶠ q : ℕ in atTop, ∀ δ ∈ Icc (0 : ℝ) 1,
    1 - 2 * √δ - ε ≤ optimum q δ ∧ optimum q δ ≤ 1 - √δ := by
  filter_upwards [eventually_ge_atTop 2, gap_tendsto.eventually_lt_const he] with q hq hg δ hδ
  obtain ⟨hl, hu⟩ := finite_bounds hq hδ
  have hx := sqrt_mem hδ
  have h0 := sqrt_nonneg δ
  constructor
  · nlinarith only [hl, hg, sq_nonneg (√δ)]
  · nlinarith only [hu, mul_nonneg h0 (sub_nonneg.mpr hx.2)]

end InformationTheory.LargeAlphabetZyablov
