/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.NegativeBinomial
public import MathlibExt.Probability.Percolation.TreePercolation
import MathlibExt.Analysis.SpecificLimits.PowerSeriesCoeffEqOfAgreeOnReciprocals
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The immigration–death chain: transient law, uniqueness and Poisson limit

In the immigration–death chain on `ℕ`, individuals arrive at rate `κ` (`n → n + 1`) and each of
them dies at rate `γ` (`n → n - 1` at rate `γ n`). The chain enters through the Kolmogorov
forward equations `d/dt p t n = immigrationDeathFlow κ γ (p t) n` of its one-dimensional laws, with
the flow `immigrationDeathFlow` of `MathlibExt.Probability.Distributions.NegativeBinomial`. For
`γ > 0`, every solution started at `m₀` that is bounded on `[0, ∞) × ℕ` is, at every time
`t ≥ 0`, the convolution of the binomial weights with parameters `m₀` and `q = e^{-γ t}` and the
Poisson weights with parameter `ν = (κ / γ)(1 - q)`, which solves the equations.

## Main definitions

* `ProbabilityTheory.immigrationDeathLaw κ γ m₀ t n`: the convolution at `n` of the binomial
  weights `StatMech.Percolation.binomialOffspringPMF m₀ q` and the Poisson weights
  `e^{-ν} ν^j / j!`.
* `ProbabilityTheory.IsImmigrationDeathForward κ γ m₀ p`: `p` solves the forward equations, with
  `p 0` the point mass at `m₀`, at every time `t ≥ 0` (one-sided at `t = 0`).

## Main results

* `isImmigrationDeathForward_immigrationDeathLaw`: for `γ ≠ 0` and every real `κ`, the weights
  solve the forward equations.
* `immigrationDeathLaw_nonneg`, `hasSum_immigrationDeathLaw`: the weights are nonnegative for
  `κ ≥ 0`, `γ > 0` and `t ≥ 0`, and they sum to `1` for all real `κ`, `γ` and `t`.
* `hasSum_immigrationDeathLaw_mul_pow`: their generating function is
  `(1 + (z - 1) e^{-γ t})^{m₀} exp ((κ / γ)(z - 1)(1 - e^{-γ t}))` at every complex `z`.
* `IsImmigrationDeathForward.eq_immigrationDeathLaw`: for `γ > 0` and every real `κ`, a solution
  of the forward equations that is bounded on `[0, ∞) × ℕ` equals the weights at every `t ≥ 0`.
* `tendsto_immigrationDeathLaw`: for `γ > 0` and every real `κ`, the weight of each state tends to
  `e^{-κ/γ} (κ/γ)^n / n!` as `t → ∞`, whatever the initial state.

## Implementation notes

The path process of the chain is not constructed. The weights solve the forward equations
because the flow splits as `κ (u(n - 1) - u(n)) + γ ((n + 1) u(n + 1) - n u(n))` and both parts
act on a convolution one factor at a time: the binomial factor solves the forward equations of the
pure-death chain, and the Poisson factor, by `immigrationDeathFlow_poisson`, those of the chain
started at `0`. Uniqueness is proved by duality with the solution `(s, n) ↦ a(s)^n b(s)` of the
backward equations on `[0, t]`, where `a(s) = 1 + (x - 1) e^{-γ (t - s)}` and
`b(s) = exp ((κ / γ)(x - 1)(1 - e^{-γ (t - s)}))` for `|x| < 1`: along a bounded solution the
partial sums of `∑ n, p s n a(s)^n b(s)` change by a boundary term that tends to `0`, so the
generating function of `p t` is that of the weights on `(-1, 1)`, and the coefficients agree by
`coeff_eq_of_tsum_eq_on_inv_nat_add_two`, from
`MathlibExt.Analysis.SpecificLimits.PowerSeriesCoeffEqOfAgreeOnReciprocals`.

## References

* P. E. Parham and E. Michael, *Modeling the effects of weather and climate change on malaria
  transmission*, Environ. Health Perspect. 118 (2010), 620–626, Results, "Anopheles mosquito
  population dynamics" (the Poisson limit, independent of the initial condition).
-/

@[expose] public section

open Real Filter Topology Finset
open scoped Nat

namespace ProbabilityTheory

/-- **Transient weights of the immigration–death chain.** For an immigration rate `κ`, a
per-capita death rate `γ`, an initial state `m₀` and a time `t`, put `q = e^{-γ t}` and
`ν = (κ / γ)(1 - q)`, with `κ / 0 = 0`. The weight of the state `n` is the convolution

`immigrationDeathLaw κ γ m₀ t n = ∑_{i + j = n} C(m₀, i) q^i (1 - q)^(m₀ - i) · e^{-ν} ν^j / j!`

of the binomial weights `StatMech.Percolation.binomialOffspringPMF m₀ q i`, with the exponent
`m₀ - i` truncated at `0`, and the Poisson weights with parameter `ν`, for all real `κ`, `γ` and
`t`.

Source: not stated in the main text of P. E. Parham and E. Michael, *Modeling the effects of weather
and climate change on malaria transmission*, Environ. Health Perspect. 118 (2010), 620–626, which
refers to its Supplemental Material for its stochastic population model. Defining the weights for
all real `κ`, `γ` and `t` is original to this formalization. -/
noncomputable def immigrationDeathLaw (κ γ : ℝ) (m₀ : ℕ) (t : ℝ) (n : ℕ) : ℝ :=
  ∑ x ∈ antidiagonal n, StatMech.Percolation.binomialOffspringPMF m₀ (exp (-(γ * t))) x.1 *
    (exp (-(κ / γ * (1 - exp (-(γ * t))))) * (κ / γ * (1 - exp (-(γ * t)))) ^ x.2 / x.2 !)

/-- **Forward equations of the immigration–death chain.** For an immigration rate `κ`, a
per-capita death rate `γ` and an initial state `m₀`, a family `p : ℝ → ℕ → ℝ` of weights on the
states solves the Kolmogorov forward equations of the immigration–death chain started at `m₀` when
`p 0 n` is `1` for `n = m₀` and `0` otherwise, and, for every state `n` and every time `t ≥ 0`, the
function `s ↦ p s n` has derivative `immigrationDeathFlow κ γ (p t) n` at `t` within `[0, ∞)`, a
right derivative at `t = 0`. Here `immigrationDeathFlow κ γ u n` is
`κ u(n - 1) + γ (n + 1) u(n + 1) - (κ + γ n) u(n)`, with no term `κ u(n - 1)` at `n = 0`: the
chain moves `n → n + 1` at rate `κ` and `n → n - 1` at rate `γ n`.

Source: not stated in the main text of P. E. Parham and E. Michael, *Modeling the effects of weather
and climate change on malaria transmission*, Environ. Health Perspect. 118 (2010), 620–626, which
names the chain by its birth rate and per-capita death rate and refers to its Supplemental Material
for its stochastic population model. Encoding the equations as this predicate, with derivatives
within `[0, ∞)`, is original to this formalization. -/
structure IsImmigrationDeathForward (κ γ : ℝ) (m₀ : ℕ) (p : ℝ → ℕ → ℝ) : Prop where
  /-- The chain starts at `m₀`. -/
  initial : ∀ n, p 0 n = if n = m₀ then 1 else 0
  /-- The forward equations hold at every time `t ≥ 0`, one-sided at `t = 0`. -/
  hasDerivWithinAt : ∀ n t, 0 ≤ t →
    HasDerivWithinAt (fun s => p s n) (immigrationDeathFlow κ γ (p t) n) (Set.Ici 0) t

/-! ### Convolution of weights on `ℕ` -/

-- The convolution `(b ⋆ c) n = ∑_{i + j = n} b i c j` of two sequences.
private noncomputable def conv (b c : ℕ → ℝ) (n : ℕ) : ℝ := ∑ x ∈ antidiagonal n, b x.1 * c x.2

-- The weight of the previous state, `0` below the state `0`.
private def prev (u : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => u n

-- The flow splits into an immigration part and a death part.
private lemma flow_eq (κ γ : ℝ) (u : ℕ → ℝ) (n : ℕ) :
    immigrationDeathFlow κ γ u n =
      κ * (prev u n - u n) + γ * ((n + 1) * u (n + 1) - n * u n) := by
  rcases n with _ | n
  · simp [immigrationDeathFlow, prev]
    ring
  · simp only [immigrationDeathFlow, prev]
    push_cast
    ring

private lemma prev_conv (b c : ℕ → ℝ) (n : ℕ) : prev (conv b c) n = conv b (prev c) n := by
  rcases n with _ | n
  · simp [prev, conv]
  · simp only [prev, conv]
    rw [Finset.Nat.sum_antidiagonal_succ']
    simp

private lemma natCast_mul_conv (b c : ℕ → ℝ) (m : ℕ) :
    (m : ℝ) * conv b c m = ∑ x ∈ antidiagonal m, (x.1 : ℝ) * b x.1 * c x.2 +
      ∑ x ∈ antidiagonal m, b x.1 * ((x.2 : ℝ) * c x.2) := by
  rw [conv, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' : (x.1 : ℝ) + x.2 = m := by exact_mod_cast Finset.mem_antidiagonal.1 hx
  rw [← hx']
  ring

private lemma death_conv (b c : ℕ → ℝ) (n : ℕ) :
    (n + 1 : ℝ) * conv b c (n + 1) - n * conv b c n =
      conv (fun i => (i + 1) * b (i + 1) - i * b i) c n +
        conv b (fun j => (j + 1) * c (j + 1) - j * c j) n := by
  have h1 := natCast_mul_conv b c (n + 1)
  rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ'] at h1
  push_cast at h1
  rw [h1, natCast_mul_conv b c n]
  simp only [conv, mul_sub, sub_mul, Finset.sum_sub_distrib]
  ring

private lemma flow_conv (κ γ : ℝ) (b c : ℕ → ℝ) (n : ℕ) :
    immigrationDeathFlow κ γ (conv b c) n =
      conv (immigrationDeathFlow 0 γ b) c n + conv b (immigrationDeathFlow κ γ c) n := by
  have hb : immigrationDeathFlow 0 γ b = fun i => γ * ((i + 1) * b (i + 1) - i * b i) := by
    funext i
    rw [flow_eq]
    ring
  have hc : immigrationDeathFlow κ γ c =
      fun j => κ * (prev c j - c j) + γ * ((j + 1) * c (j + 1) - j * c j) := by
    funext j
    rw [flow_eq]
  rw [flow_eq, prev_conv, hb, hc, death_conv]
  simp only [conv, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

/-! ### The binomial and Poisson factors -/

-- The binomial weights of the initial individuals still alive at time `t`.
private noncomputable def survivors (γ : ℝ) (m₀ : ℕ) (t : ℝ) (i : ℕ) : ℝ :=
  StatMech.Percolation.binomialOffspringPMF m₀ (exp (-(γ * t))) i

-- The Poisson weights with parameter `ν`.
private noncomputable def poisW (ν : ℝ) (j : ℕ) : ℝ := exp (-ν) * ν ^ j / j !

-- The mean number of recruits alive at time `t`.
private noncomputable def recruits (κ γ t : ℝ) : ℝ := κ / γ * (1 - exp (-(γ * t)))

private lemma immigrationDeathLaw_eq_conv (κ γ : ℝ) (m₀ : ℕ) (t : ℝ) :
    immigrationDeathLaw κ γ m₀ t = conv (survivors γ m₀ t) (poisW (recruits κ γ t)) := rfl

private lemma survivors_zero (γ : ℝ) (m₀ i : ℕ) :
    survivors γ m₀ 0 i = if i = m₀ then 1 else 0 := by
  simp only [survivors, StatMech.Percolation.binomialOffspringPMF, mul_zero, neg_zero, exp_zero,
    one_pow, mul_one, sub_self]
  rcases lt_trichotomy i m₀ with h | rfl | h
  · simp [zero_pow (Nat.sub_ne_zero_of_lt h), h.ne]
  · simp
  · simp [Nat.choose_eq_zero_of_lt h, h.ne']

private lemma poisW_zero (j : ℕ) : poisW 0 j = if j = 0 then 1 else 0 := by
  rcases j with _ | j <;> simp [poisW]

-- At time `0` the weights are the point mass at the initial state.
theorem immigrationDeathLaw_time_zero (κ γ : ℝ) (m₀ n : ℕ) :
    immigrationDeathLaw κ γ m₀ 0 n = if n = m₀ then 1 else 0 := by
  have hr : recruits κ γ 0 = 0 := by simp [recruits]
  rw [immigrationDeathLaw_eq_conv, conv, hr]
  simp only [survivors_zero, poisW_zero]
  rw [Finset.sum_eq_single (n, 0)]
  · simp
  · intro x hx hne
    have h2 : x.2 ≠ 0 := by
      intro h
      apply hne
      have hx' := Finset.mem_antidiagonal.1 hx
      ext
      · simp only [h, add_zero] at hx'
        exact hx'
      · exact h
    simp [h2]
  · intro h
    exact absurd (Finset.mem_antidiagonal.2 (by simp)) h

private lemma hasDerivAt_survival (γ t : ℝ) :
    HasDerivAt (fun s => exp (-(γ * s))) (-γ * exp (-(γ * t))) t := by
  have h := ((hasDerivAt_id t).const_mul (-γ)).exp
  convert h using 1
  · funext s
    simp [neg_mul]
  · simp only [id, mul_one, neg_mul]
    ring

private lemma hasDerivAt_survivors (γ : ℝ) (m₀ i : ℕ) (t : ℝ) :
    HasDerivAt (fun s => survivors γ m₀ s i)
      (γ * ((i + 1) * survivors γ m₀ t (i + 1) - i * survivors γ m₀ t i)) t := by
  have hq := hasDerivAt_survival γ t
  have h := ((hq.pow i).const_mul (m₀.choose i : ℝ)).mul ((hq.const_sub 1).pow (m₀ - i))
  convert h using 1
  · funext s
    simp [survivors, StatMech.Percolation.binomialOffspringPMF]
  · simp only [survivors, StatMech.Percolation.binomialOffspringPMF, Pi.pow_apply]
    set q := exp (-(γ * t))
    have hc : ((m₀.choose (i + 1) : ℕ) : ℝ) * (i + 1) = (m₀.choose i : ℝ) * ((m₀ - i : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq m₀ i
    have hpow : (i : ℝ) * q ^ (i - 1) * q = i * q ^ i := by
      rcases i with _ | i
      · simp
      · rw [Nat.add_sub_cancel, pow_succ]
        ring
    rw [Nat.sub_sub m₀ i 1]
    linear_combination (γ * q ^ (i + 1) * (1 - q) ^ (m₀ - (i + 1))) * hc +
      (γ * (m₀.choose i : ℝ) * (1 - q) ^ (m₀ - i)) * hpow

private lemma hasDerivAt_poisW {ν : ℝ → ℝ} {ν' t : ℝ} (hν : HasDerivAt ν ν' t) (j : ℕ) :
    HasDerivAt (fun s => poisW (ν s) j) (ν' * (prev (poisW (ν t)) j - poisW (ν t) j)) t := by
  have h := ((hν.neg.exp).mul (hν.pow j)).div_const (j ! : ℝ)
  convert h using 1
  · funext s
    simp [poisW]
  · simp only [Pi.neg_apply, Pi.pow_apply]
    rcases j with _ | j
    · simp [poisW, prev]
      ring
    · simp only [poisW, prev, Nat.factorial_succ, Nat.add_sub_cancel]
      push_cast
      field_simp
      ring

private lemma flow_poisW {κ γ : ℝ} (hγ : γ ≠ 0) (ν : ℝ) (j : ℕ) :
    immigrationDeathFlow κ γ (poisW ν) j = (κ - γ * ν) * (prev (poisW ν) j - poisW ν j) := by
  have h0 := immigrationDeathFlow_poisson (κ := γ * ν) hγ j
  have hν : γ * ν / γ = ν := by field_simp
  simp only [hν] at h0
  change immigrationDeathFlow (γ * ν) γ (poisW ν) j = 0 at h0
  rw [flow_eq] at h0 ⊢
  linear_combination h0

private lemma hasDerivAt_recruits {γ : ℝ} (hγ : γ ≠ 0) (κ t : ℝ) :
    HasDerivAt (fun s => recruits κ γ s) (κ - γ * recruits κ γ t) t := by
  have h := ((hasDerivAt_survival γ t).const_sub 1).const_mul (κ / γ)
  convert h using 1
  · rfl
  · simp only [recruits]
    field_simp
    ring

-- For `γ ≠ 0` the weights are differentiable in time at every real `t`, with the derivative that
-- the forward equations ask for.
theorem hasDerivAt_immigrationDeathLaw {γ : ℝ} (hγ : γ ≠ 0) (κ : ℝ) (m₀ : ℕ) (t : ℝ) (n : ℕ) :
    HasDerivAt (fun s => immigrationDeathLaw κ γ m₀ s n)
      (immigrationDeathFlow κ γ (immigrationDeathLaw κ γ m₀ t) n) t := by
  simp only [immigrationDeathLaw_eq_conv]
  rw [flow_conv]
  have hb : immigrationDeathFlow 0 γ (survivors γ m₀ t) =
      fun i => γ * ((i + 1) * survivors γ m₀ t (i + 1) - i * survivors γ m₀ t i) := by
    funext i
    rw [flow_eq]
    ring
  have hc : immigrationDeathFlow κ γ (poisW (recruits κ γ t)) = fun j =>
      (κ - γ * recruits κ γ t) * (prev (poisW (recruits κ γ t)) j - poisW (recruits κ γ t) j) :=
    funext (flow_poisW hγ _)
  rw [hb, hc]
  simp only [conv, ← Finset.sum_add_distrib]
  refine HasDerivAt.fun_sum fun x _ => ?_
  exact (hasDerivAt_survivors γ m₀ x.1 t).mul (hasDerivAt_poisW (hasDerivAt_recruits hγ κ t) x.2)

/-- **The immigration–death weights solve the forward equations.** For every immigration rate
`κ`, every per-capita death rate `γ ≠ 0` and every initial state `m₀`, the family
`t ↦ immigrationDeathLaw κ γ m₀ t` solves the Kolmogorov forward equations of the
immigration–death chain started at `m₀` (`IsImmigrationDeathForward κ γ m₀`).

Source: not stated in the main text of P. E. Parham and E. Michael, *Modeling the effects of weather
and climate change on malaria transmission*, Environ. Health Perspect. 118 (2010), 620–626, which
refers to its Supplemental Material for its stochastic population model. Stating it for every real
`κ` and every `γ ≠ 0` is original to this formalization. -/
theorem isImmigrationDeathForward_immigrationDeathLaw {γ : ℝ} (hγ : γ ≠ 0) (κ : ℝ) (m₀ : ℕ) :
    IsImmigrationDeathForward κ γ m₀ (immigrationDeathLaw κ γ m₀) where
  initial := immigrationDeathLaw_time_zero κ γ m₀
  hasDerivWithinAt n t _ := (hasDerivAt_immigrationDeathLaw hγ κ m₀ t n).hasDerivWithinAt

/-! ### The generating function and the normalization -/

-- The binomial factor of the generating function, at a complex argument; `treeGF_eq_pgf` is its
-- form at a real argument.
private lemma hasSum_survivors_mul_pow (γ : ℝ) (m₀ : ℕ) (t : ℝ) (z : ℂ) :
    HasSum (fun i => (survivors γ m₀ t i : ℂ) * z ^ i) ((1 + (z - 1) * exp (-(γ * t))) ^ m₀) := by
  have hzero : ∀ i ∉ range (m₀ + 1), (survivors γ m₀ t i : ℂ) * z ^ i = 0 := by
    intro i hi
    have hi' : m₀ < i := by simpa [Nat.lt_succ_iff] using hi
    simp [survivors, StatMech.Percolation.binomialOffspringPMF, Nat.choose_eq_zero_of_lt hi']
  convert hasSum_sum_of_ne_finset_zero hzero using 1
  · rw [show (1 + (z - 1) * (exp (-(γ * t)) : ℂ)) =
        (exp (-(γ * t)) : ℂ) * z + (1 - exp (-(γ * t))) by ring, add_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [survivors, StatMech.Percolation.binomialOffspringPMF]
    push_cast
    ring
  · infer_instance

-- The Poisson factor of the generating function.
private lemma hasSum_poisW_mul_pow (ν : ℝ) (z : ℂ) :
    HasSum (fun j => (poisW ν j : ℂ) * z ^ j) (Complex.exp (ν * (z - 1))) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp ((ν : ℂ) * z)).mul_left (Complex.exp (-ν))
  rw [← Complex.exp_eq_exp_ℂ, ← Complex.exp_add] at h
  convert h using 1
  · funext j
    simp only [poisW]
    push_cast
    ring
  · congr 1
    ring

private lemma summable_norm_poisW_mul_pow (ν : ℝ) (z : ℂ) :
    Summable fun j => ‖(poisW ν j : ℂ) * z ^ j‖ := by
  refine ((Real.summable_pow_div_factorial (|ν| * ‖z‖)).mul_left (exp (-ν))).congr fun j => ?_
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, poisW, abs_div, abs_mul, abs_pow,
    abs_of_pos (exp_pos _), Nat.abs_cast, mul_pow]
  ring

/-- **Generating function of the immigration–death weights.** For all real `κ`, `γ` and `t`,
every initial state `m₀` and every complex number `z`, the series
`∑ n, immigrationDeathLaw κ γ m₀ t n z^n` converges to
`(1 + (z - 1) e^{-γ t})^{m₀} exp ((κ / γ)(z - 1)(1 - e^{-γ t}))`, read with `κ / 0 = 0`.

Source: not stated in the main text of P. E. Parham and E. Michael, *Modeling the effects of weather
and climate change on malaria transmission*, Environ. Health Perspect. 118 (2010), 620–626, which
refers to its Supplemental Material for its stochastic population model. Stating it for all real
`κ`, `γ` and `t` is original to this formalization. -/
theorem hasSum_immigrationDeathLaw_mul_pow (κ γ : ℝ) (m₀ : ℕ) (t : ℝ) (z : ℂ) :
    HasSum (fun n => (immigrationDeathLaw κ γ m₀ t n : ℂ) * z ^ n)
      ((1 + (z - 1) * exp (-(γ * t))) ^ m₀ *
        Complex.exp (κ / γ * (z - 1) * (1 - exp (-(γ * t))))) := by
  have hf := hasSum_survivors_mul_pow γ m₀ t z
  have hg := hasSum_poisW_mul_pow (recruits κ γ t) z
  have hfn : Summable fun i => ‖(survivors γ m₀ t i : ℂ) * z ^ i‖ := by
    refine summable_of_ne_finset_zero (s := range (m₀ + 1)) fun i hi => ?_
    have hi' : m₀ < i := by simpa [Nat.lt_succ_iff] using hi
    simp [survivors, StatMech.Percolation.binomialOffspringPMF, Nat.choose_eq_zero_of_lt hi']
  have hgn := summable_norm_poisW_mul_pow (recruits κ γ t) z
  have htsum := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hfn hgn
  rw [hf.tsum_eq, hg.tsum_eq] at htsum
  have hH := (summable_norm_sum_mul_antidiagonal_of_summable_norm hfn hgn).of_norm.hasSum
  rw [← htsum] at hH
  convert hH using 1
  · funext n
    rw [immigrationDeathLaw_eq_conv, conv]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [← Finset.mem_antidiagonal.1 hx, pow_add]
    ring
  · congr 2
    simp only [recruits]
    push_cast
    ring

-- The generating function at a real argument.
private lemma hasSum_immigrationDeathLaw_mul_pow_real (κ γ : ℝ) (m₀ : ℕ) (t x : ℝ) :
    HasSum (fun n => immigrationDeathLaw κ γ m₀ t n * x ^ n)
      ((1 + (x - 1) * exp (-(γ * t))) ^ m₀ * exp (κ / γ * (x - 1) * (1 - exp (-(γ * t))))) := by
  rw [← Complex.hasSum_ofReal]
  convert hasSum_immigrationDeathLaw_mul_pow κ γ m₀ t x using 1
  · funext n
    push_cast
    ring
  · push_cast
    ring

/-- **Normalization of the immigration–death weights.** For all real `κ`, `γ` and `t` and every
initial state `m₀`, the weights `immigrationDeathLaw κ γ m₀ t n` sum to `1` over the states `n`.

Source: not stated in the main text of P. E. Parham and E. Michael, *Modeling the effects of weather
and climate change on malaria transmission*, Environ. Health Perspect. 118 (2010), 620–626. Stating
it for all real `κ`, `γ` and `t` is original to this formalization. -/
theorem hasSum_immigrationDeathLaw (κ γ : ℝ) (m₀ : ℕ) (t : ℝ) :
    HasSum (immigrationDeathLaw κ γ m₀ t) 1 := by
  simpa using hasSum_immigrationDeathLaw_mul_pow_real κ γ m₀ t 1

/-- **Nonnegativity of the immigration–death weights.** For an immigration rate `κ ≥ 0`, a
per-capita death rate `γ > 0`, a time `t ≥ 0`, every initial state `m₀` and every state `n`,
`0 ≤ immigrationDeathLaw κ γ m₀ t n`.

Source: not stated in the main text of P. E. Parham and E. Michael, *Modeling the effects of weather
and climate change on malaria transmission*, Environ. Health Perspect. 118 (2010), 620–626. -/
theorem immigrationDeathLaw_nonneg {κ γ t : ℝ} (hκ : 0 ≤ κ) (hγ : 0 < γ) (ht : 0 ≤ t)
    (m₀ n : ℕ) : 0 ≤ immigrationDeathLaw κ γ m₀ t n := by
  have hq1 : exp (-(γ * t)) ≤ 1 := exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hγ.le ht))
  have h1q : 0 ≤ 1 - exp (-(γ * t)) := by linarith
  have hν : 0 ≤ κ / γ * (1 - exp (-(γ * t))) := mul_nonneg (div_nonneg hκ hγ.le) h1q
  refine Finset.sum_nonneg fun x _ => mul_nonneg ?_ ?_
  · unfold StatMech.Percolation.binomialOffspringPMF
    positivity
  · positivity

/-! ### The Poisson limit -/

/-- **Poisson limit of the immigration–death chain.** For a per-capita death rate `γ > 0`, every
real `κ`, every initial state `m₀` and every state `n`,
`immigrationDeathLaw κ γ m₀ t n → e^{-κ/γ} (κ/γ)^n / n!` as `t → ∞`. For `κ ≥ 0` the limit is the
Poisson law with mean `κ / γ`, whatever the initial state.

Source: P. E. Parham and E. Michael, *Modeling the effects of weather and climate change on
malaria transmission*, Environ. Health Perspect. 118 (2010), 620–626, Results, "Anopheles
mosquito population dynamics": the Poisson limit with mean `λ(R, T)/μ(T)`, independent of the
initial condition, for the chain with birth rate `λ(R, T)` and per-capita death rate `μ(T)`. The
statement for these weights, and for every real `κ`, is original to this formalization. -/
theorem tendsto_immigrationDeathLaw {γ : ℝ} (hγ : 0 < γ) (κ : ℝ) (m₀ n : ℕ) :
    Tendsto (fun t => immigrationDeathLaw κ γ m₀ t n) atTop
      (𝓝 (exp (-(κ / γ)) * (κ / γ) ^ n / n !)) := by
  have hφ : Continuous fun q : ℝ => ∑ x ∈ antidiagonal n,
      StatMech.Percolation.binomialOffspringPMF m₀ q x.1 *
        (exp (-(κ / γ * (1 - q))) * (κ / γ * (1 - q)) ^ x.2 / x.2 !) := by
    simp only [StatMech.Percolation.binomialOffspringPMF]
    fun_prop
  have hq : Tendsto (fun t => exp (-(γ * t))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hγ)
  have h0 : ∑ x ∈ antidiagonal n, StatMech.Percolation.binomialOffspringPMF m₀ 0 x.1 *
      (exp (-(κ / γ * (1 - 0))) * (κ / γ * (1 - 0)) ^ x.2 / x.2 !) =
        exp (-(κ / γ)) * (κ / γ) ^ n / n ! := by
    simp only [sub_zero, mul_one]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_eq_single 0]
    · simp [StatMech.Percolation.binomialOffspringPMF]
    · intro k _ hk
      simp [StatMech.Percolation.binomialOffspringPMF, zero_pow hk]
    · intro h
      simp at h
  have h := (hφ.tendsto 0).comp hq
  rw [h0] at h
  exact h.congr fun t => by simp only [Function.comp_apply, immigrationDeathLaw]

/-! ### Uniqueness of bounded solutions -/

-- `e^{-γ (t - s)}`, the survival probability over the time left after `s`.
private noncomputable def dualW (γ t s : ℝ) : ℝ := exp (-(γ * (t - s)))

-- The base `a s = 1 + (x - 1) e^{-γ (t - s)}` of the backward solution `a s ^ n * b s`.
private noncomputable def dualA (γ t x s : ℝ) : ℝ := 1 + (x - 1) * dualW γ t s

-- The factor `b s = exp ((κ / γ) (x - 1) (1 - e^{-γ (t - s)}))` of the backward solution.
private noncomputable def dualB (κ γ t x s : ℝ) : ℝ := exp (κ / γ * (x - 1) * (1 - dualW γ t s))

private lemma hasDerivAt_dualW (γ t s : ℝ) : HasDerivAt (dualW γ t) (γ * dualW γ t s) s := by
  refine (((hasDerivAt_id s).const_sub t).const_mul γ).neg.exp.congr_deriv ?_
  simp only [Pi.neg_apply, id, dualW]
  ring

private lemma hasDerivAt_dualA (γ t x s : ℝ) :
    HasDerivAt (dualA γ t x) (γ * (dualA γ t x s - 1)) s := by
  refine (((hasDerivAt_dualW γ t s).const_mul (x - 1)).const_add 1).congr_deriv ?_
  simp only [dualA]
  ring

private lemma hasDerivAt_dualB {γ : ℝ} (hγ : γ ≠ 0) (κ t x s : ℝ) :
    HasDerivAt (dualB κ γ t x) (-κ * (dualA γ t x s - 1) * dualB κ γ t x s) s := by
  refine (((hasDerivAt_dualW γ t s).const_sub 1).const_mul (κ / γ * (x - 1))).exp.congr_deriv ?_
  simp only [dualA, dualB]
  field_simp
  ring

-- Duality: the backward solution `(s, n) ↦ a s ^ n * b s` gives the generating function of a
-- bounded solution of the forward equations.
private lemma hasSum_pow_of_isImmigrationDeathForward {κ γ C : ℝ} {m₀ : ℕ} {p : ℝ → ℕ → ℝ}
    (hγ : 0 < γ) (hp : IsImmigrationDeathForward κ γ m₀ p) (hb : ∀ t n, 0 ≤ t → |p t n| ≤ C)
    {t : ℝ} (ht : 0 ≤ t) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n => p t n * x ^ n)
      ((1 + (x - 1) * exp (-(γ * t))) ^ m₀ * exp (κ / γ * (x - 1) * (1 - exp (-(γ * t))))) := by
  rcases ht.eq_or_lt with rfl | ht
  · convert hasSum_ite_eq m₀ (x ^ m₀) using 1
    · funext n
      rw [hp.initial]
      split_ifs <;> simp_all
    · simp
  have hC : 0 ≤ C := (abs_nonneg _).trans (hb 0 0 le_rfl)
  set r := 1 - exp (-(γ * t)) * (1 - |x|) with hr_def
  have hE0 : 0 < exp (-(γ * t)) := exp_pos _
  have hE1 : exp (-(γ * t)) ≤ 1 := exp_le_one_iff.2 (by nlinarith)
  have hx0 : 0 ≤ |x| := abs_nonneg x
  have hr1 : r < 1 := by nlinarith
  have hr0 : 0 ≤ r := by nlinarith
  -- Bounds on `[0, t]`.
  have hW : ∀ s ∈ Set.Icc 0 t, exp (-(γ * t)) ≤ dualW γ t s ∧ dualW γ t s ≤ 1 := by
    intro s hs
    refine ⟨exp_le_exp.2 (by nlinarith [hs.1]), exp_le_one_iff.2 (by nlinarith [hs.2])⟩
  have hA : ∀ s ∈ Set.Icc 0 t, |dualA γ t x s| ≤ r := by
    intro s hs
    obtain ⟨hw0, hw1⟩ := hW s hs
    have : dualA γ t x s = (1 - dualW γ t s) + dualW γ t s * x := by simp only [dualA]; ring
    rw [this]
    calc |(1 - dualW γ t s) + dualW γ t s * x| ≤ |1 - dualW γ t s| + |dualW γ t s * x| :=
          abs_add_le _ _
      _ = (1 - dualW γ t s) + dualW γ t s * |x| := by
          rw [abs_of_nonneg (by linarith), abs_mul, abs_of_nonneg (by linarith)]
      _ ≤ r := by nlinarith
  set Bmax := exp (2 * |κ / γ|)
  have hB : ∀ s ∈ Set.Icc 0 t, 0 < dualB κ γ t x s ∧ dualB κ γ t x s ≤ Bmax := by
    intro s hs
    obtain ⟨hw0, hw1⟩ := hW s hs
    refine ⟨exp_pos _, exp_le_exp.2 ?_⟩
    have h1 : |x - 1| ≤ 2 := by
      rw [abs_le]
      constructor <;> linarith [abs_lt.1 hx]
    have h2 : |1 - dualW γ t s| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    calc κ / γ * (x - 1) * (1 - dualW γ t s) ≤ |κ / γ * (x - 1) * (1 - dualW γ t s)| :=
          le_abs_self _
      _ = |κ / γ| * |x - 1| * |1 - dualW γ t s| := by rw [abs_mul, abs_mul]
      _ ≤ |κ / γ| * 2 * 1 := by gcongr
      _ = 2 * |κ / γ| := by ring
  -- The terms and their derivatives.
  let g : ℕ → ℝ → ℝ := fun n s => p s n * (dualA γ t x s ^ n * dualB κ γ t x s)
  let g' : ℕ → ℝ → ℝ := fun n s =>
    immigrationDeathFlow κ γ (p s) n * (dualA γ t x s ^ n * dualB κ γ t x s) +
      p s n * ((n * dualA γ t x s ^ (n - 1) * (γ * (dualA γ t x s - 1))) * dualB κ γ t x s +
        dualA γ t x s ^ n * (-κ * (dualA γ t x s - 1) * dualB κ γ t x s))
  have hg : ∀ n, ∀ s ∈ Set.Icc 0 t, HasDerivWithinAt (g n) (g' n s) (Set.Icc 0 t) s := by
    intro n s hs
    have h1 := (hp.hasDerivWithinAt n s hs.1).mono
      (Set.Icc_subset_Ici_self : Set.Icc (0 : ℝ) t ⊆ Set.Ici 0)
    have h2 := (((hasDerivAt_dualA γ t x s).pow n).mul
      (hasDerivAt_dualB hγ.ne' κ t x s)).hasDerivWithinAt (s := Set.Icc 0 t)
    exact h1.mul h2
  -- Telescoping.
  let Ψ : ℕ → ℝ → ℝ := fun k s => dualB κ γ t x s * dualA γ t x s ^ k *
    (κ * dualA γ t x s * p s k - γ * (k + 1) * p s (k + 1))
  have htel : ∀ k s, ∑ n ∈ range (k + 1), g' n s = -Ψ k s := by
    intro k s
    induction k with
    | zero =>
      simp only [zero_add, range_one, sum_singleton, g', Ψ, immigrationDeathFlow]
      push_cast
      ring
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [g', Ψ, immigrationDeathFlow, Nat.add_sub_cancel]
      push_cast
      ring
  have hΨ : ∀ k, ∀ s ∈ Set.Icc 0 t, |Ψ k s| ≤ Bmax * r ^ k * ((|κ| + γ * (k + 1)) * C) := by
    intro k s hs
    obtain ⟨hB0, hB1⟩ := hB s hs
    have hAs := hA s hs
    have hpk := hb s k hs.1
    have hpk1 := hb s (k + 1) hs.1
    have hk : (0 : ℝ) ≤ k + 1 := by positivity
    calc |Ψ k s| = dualB κ γ t x s * |dualA γ t x s| ^ k *
          |κ * dualA γ t x s * p s k - γ * (k + 1) * p s (k + 1)| := by
          simp only [Ψ, abs_mul, abs_pow, abs_of_pos hB0]
      _ ≤ Bmax * r ^ k * (|κ| * 1 * C + γ * (k + 1) * C) := by
          gcongr
          calc |κ * dualA γ t x s * p s k - γ * (k + 1) * p s (k + 1)|
              ≤ |κ * dualA γ t x s * p s k| + |γ * (k + 1) * p s (k + 1)| := abs_sub _ _
            _ = |κ| * |dualA γ t x s| * |p s k| + γ * (k + 1) * |p s (k + 1)| := by
                rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hγ, abs_of_nonneg hk]
            _ ≤ |κ| * 1 * C + γ * (k + 1) * C := by
                gcongr
                linarith
      _ = Bmax * r ^ k * ((|κ| + γ * (k + 1)) * C) := by ring
  -- The mean value inequality on `[0, t]` for the partial sums.
  have hmvt : ∀ k, |∑ n ∈ range (k + 1), g n t - ∑ n ∈ range (k + 1), g n 0| ≤
      Bmax * r ^ k * ((|κ| + γ * (k + 1)) * C) * t := by
    intro k
    have hd : ∀ s ∈ Set.Icc 0 t, HasDerivWithinAt (fun u => ∑ n ∈ range (k + 1), g n u)
        (-Ψ k s) (Set.Icc 0 t) s := by
      intro s hs
      rw [← htel k s]
      exact HasDerivWithinAt.fun_sum fun n _ => hg n s hs
    have := norm_image_sub_le_of_norm_deriv_le_segment' hd
      (fun s hs => by rw [norm_neg, Real.norm_eq_abs]; exact hΨ k s (Set.Ico_subset_Icc_self hs))
      t ⟨ht.le, le_rfl⟩
    simpa [Real.norm_eq_abs] using this
  have hgt : ∀ n, g n t = p t n * x ^ n := by
    intro n
    simp [g, dualA, dualB, dualW]
  have hg0 : ∀ k, m₀ ≤ k → ∑ n ∈ range (k + 1), g n 0 =
      (1 + (x - 1) * exp (-(γ * t))) ^ m₀ * exp (κ / γ * (x - 1) * (1 - exp (-(γ * t)))) := by
    intro k hk
    simp only [g, hp.initial, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq']
    simp [Finset.mem_range, Nat.lt_succ_of_le hk, dualA, dualB, dualW]
  -- Passing to the limit.
  have hsum : Summable fun n => p t n * x ^ n := by
    refine Summable.of_norm_bounded (g := fun n => C * |x| ^ n)
      ((summable_geometric_of_lt_one hx0 hx).mul_left C) fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_right (hb t n ht.le) (by positivity)
  refine hsum.hasSum_iff_tendsto_nat.2 ?_
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun k : ℕ => Bmax * r ^ k * ((|κ| + γ * (k + 1)) * C) * t) atTop (𝓝 0) := by
    have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
    have h2 := tendsto_self_mul_const_pow_of_abs_lt_one (show |r| < 1 by rwa [abs_of_nonneg hr0])
    have := ((h1.const_mul (|κ| + γ)).add (h2.const_mul γ)).const_mul (Bmax * C * t)
    simp only [mul_zero, add_zero] at this
    refine this.congr fun k => ?_
    ring
  refine squeeze_zero' (Eventually.of_forall fun k => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop m₀] with k hk
  have h := hmvt k
  rw [hg0 k hk] at h
  simp only [hgt] at h
  rw [Real.norm_eq_abs]
  exact h

/-- **Uniqueness for the immigration–death forward equations.** Let `γ > 0`, let `κ` and `C` be
real numbers and let `m₀` be a state. If `p` solves the Kolmogorov forward equations of the
immigration–death chain started at `m₀` (`IsImmigrationDeathForward κ γ m₀ p`) and `|p t n| ≤ C`
for every state `n` and every time `t ≥ 0`, then `p t = immigrationDeathLaw κ γ m₀ t` for every
`t ≥ 0`. In particular, with `C = 1`, this holds for a solution whose values `p t`, `t ≥ 0`, are
probability laws on `ℕ`.

Source: not stated in the main text of P. E. Parham and E. Michael, *Modeling the effects of weather
and climate change on malaria transmission*, Environ. Health Perspect. 118 (2010), 620–626, which
refers to its Supplemental Material for its stochastic population model. The class of solutions
bounded on `[0, ∞) × ℕ` in which uniqueness is stated, and stating it for every real `κ`, are
original to this formalization. -/
theorem IsImmigrationDeathForward.eq_immigrationDeathLaw {κ γ C : ℝ} {m₀ : ℕ}
    {p : ℝ → ℕ → ℝ} (hγ : 0 < γ) (hp : IsImmigrationDeathForward κ γ m₀ p)
    (hb : ∀ t n, 0 ≤ t → |p t n| ≤ C) {t : ℝ} (ht : 0 ≤ t) :
    p t = immigrationDeathLaw κ γ m₀ t := by
  have hpgf := fun x (hx : |x| < 1) => hasSum_pow_of_isImmigrationDeathForward hγ hp hb ht hx
  have hlaw := hasSum_immigrationDeathLaw_mul_pow_real κ γ m₀ t
  funext n
  open MathlibExt.Analysis.SpecificLimits.PowerSeriesCoeffEqOfAgreeOnReciprocalsWanted in
  refine coeff_eq_of_tsum_eq_on_inv_nat_add_two (p t) (immigrationDeathLaw κ γ m₀ t)
    (fun x hx => (hpgf x hx).summable) (fun x _ => (hlaw x).summable) (fun k => ?_) n
  have hk : |(1 : ℝ) / (k + 2)| < 1 := by
    rw [abs_of_pos (by positivity), div_lt_one (by positivity)]
    linarith
  rw [(hpgf _ hk).tsum_eq, (hlaw _).tsum_eq]

end ProbabilityTheory
