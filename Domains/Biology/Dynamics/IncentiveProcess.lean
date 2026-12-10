/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.ReplicatorStability
public import MathlibExt.Probability.Distributions.Multinomial
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order.Real
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stationary stability of the incentive process

A population of `N` individuals of finitely many types `ι` is in a state `a : ι → ℕ` with
`∑_i a_i = N`, with population distribution `ā = a / N` (`popDist`). Reproduction weights `p(ā)`,
for instance the incentive-proportionate ones `p_i(ā) = ∑_k φ_k(ā) M_{ki} / ∑_k φ_k(ā)` of an
incentive `φ` and a mutation matrix `M` (`reproductionProb`), define two kernels on the states,
which are the transition probabilities of Markov chains when `p(ā)` is a probability vector:

* the **incentive process** (`incentiveKernel`): an individual of type `α`, chosen with
  probability `p_α(ā)`, reproduces and an individual chosen uniformly dies, so the state moves to
  `a + i_{αβ}`, with one more individual of type `α` and one fewer of type `β`, with probability
  `p_α(ā) ā_β` for `α ≠ β`;
* the **Wright–Fisher process** (`wrightFisherKernel`): the next generation is multinomial, with
  `N` draws from `p(ā)`.

With `E(ā)` the one-step mean of the population distribution (`expectedDist`) and the divergences
`D̂_d` (`divergence`), which run from `½ ‖x - y‖²` at `d = 0` to the relative entropy at `d = 1`,
the incentive process has `E(ā) = ((N - 1) / N) ā + p(ā) / N` and the Wright–Fisher process has
`E(ā) = p(ā)` whenever the weights `p(ā)` add up to `1`. So for both, `ā = p(ā)` (an ISS candidate)
exactly when `E(ā) = ā`, exactly when `D̂_d(E(ā), ā) = 0` for every `0 ≤ d ≤ 1`.

For two types the incentive process is a birth–death chain on the states `(j, N - j)`. A
stationary distribution then balances the flows between neighbouring states. For reproduction
weights `p_0` continuous along the edge `(x, 1 - x)` with values in `(0, 1)`, and `p_1 = 1 - p_0`,
every local maximum and every interior local minimum of a stationary distribution satisfies
`|p_i(ā) - ā_i| < ε` once `N` is large. For the game, incentive and mutation rate of the source's
Figure 4 and `N = 12`, there is a stationary distribution, and every one has a strict local
maximum at `(3, 9)`, where `D̂_0(E(ā), ā)` is larger than at `(4, 8)`.

## Main results

* `tfae_expectedDist`: the one-step means of both processes, and the equivalence of `ā = p(ā)`,
  `E(ā) = ā` and `D̂_d(E(ā), ā) = 0` for all `0 ≤ d ≤ 1`.
* `IsStationary`: stationary distributions of a kernel on the states with `N` individuals.
* `abs_reproductionProb_sub_lt_of_isStationary`: for two types, reproduction weights `p_0`
  continuous along the edge with values in `(0, 1)`, and large `N`, every local maximum and every
  interior local minimum of a stationary distribution satisfies `|p_i(ā) - ā_i| < ε`.
* `isStationary_lt_and_divergence_lt`: a stationary distribution with a strict local maximum that
  is not a local minimum of `D̂_0(E(ā), ā)`.

## Implementation notes

The states are the functions `a : ι → ℕ` with `∑_i a_i = N`, the finset `piAntidiag univ N`, and the
kernels are real weights `T a b`, which are probabilities on these states when `p(ā)` is a
probability vector. For two types, the stationarity equations at the states
`(0, N), (1, N - 1), …` give the balance of the flows `s_j T_j^{j+1} = s_{j+1} T_{j+1}^j` one state
at a time, and with positive flows every stationary distribution is positive. At an interior local
maximum `j` the balance gives `T_j^{j+1} ≤ T_{j+1}^j` and `T_j^{j-1} ≤ T_{j-1}^j`, so
`p_0(ā) - ā_0 = T_j^{j+1} - T_j^{j-1}` is at most `T_{j+1}^j - T_j^{j-1}` and at least
`T_j^{j+1} - T_{j-1}^j`. In absolute value these two differences of the same function at
neighbouring states are at most `1 / N` plus the change of `p_0` between neighbouring states, which
uniform continuity on `[0, 1]` makes small. Minima are similar. The stationary distribution of the
example is the product of the ratios `T_i^{i+1} / T_{i+1}^i`, and its comparisons are exact
rational arithmetic.

## References

* M. Harper and D. Fryer, "Stationary stability for evolutionary dynamics in finite populations",
  Entropy 18 (2016) 316, https://doi.org/10.3390/e18090316; numbering of arXiv:1311.0941v3 (the
  version read): Section 2 (the incentive and Wright–Fisher processes, Eqs. (1)–(4)), Section 3
  (Eq. (6) and Propositions 1 and 2) and Section 4 (Lemma 1, Theorem 1 and Figure 4).
-/

@[expose] public section

namespace Domains.Biology.Dynamics.IncentiveProcess

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The processes -/

/-- The **incentive-proportionate reproduction weights** of an incentive `φ` and a matrix `M` at
`x`: `p_i(x) = ∑_k φ_k(x) M_{ki} / ∑_k φ_k(x)`, with `p(x) = 0` when `∑_k φ_k(x) = 0`. When the
entries of `φ(x)` are nonnegative with a positive sum and the rows of `M` are probability vectors,
`p(x)` is a probability vector: the distribution of the type of the offspring when the parent has
type `k` with probability proportional to `φ_k(x)` and a parent of type `k` has an offspring of
type `i` with probability `M_{ki}`.

Source: introduced here, for the incentive-proportionate selection probabilities of M. Harper and
D. Fryer, "Stationary stability for evolutionary dynamics in finite populations", Entropy 18
(2016) 316, https://doi.org/10.3390/e18090316; numbering of arXiv:1311.0941v3 (the version read),
Section 2.1, Eq. (1), stated there for an incentive that is positive at the interior states and a
mutation matrix with entries in `[0, 1]`, which may depend on the state. -/
noncomputable def reproductionProb (φ : (ι → ℝ) → ι → ℝ) (M : Matrix ι ι ℝ) (x : ι → ℝ) (i : ι) :
    ℝ :=
  (∑ k, φ x k * M k i) / ∑ k, φ x k

/-- The **population distribution** `ā = a / N` of the population state `a`, in which `a_i`
individuals have type `i`, with `ā = 0` when `N = 0`.

Source: introduced here, for the population distribution of M. Harper and D. Fryer, "Stationary
stability for evolutionary dynamics in finite populations", Entropy 18 (2016) 316,
https://doi.org/10.3390/e18090316; numbering of arXiv:1311.0941v3 (the version read), Section 2.1,
stated there for a population of `N = ∑_i a_i` individuals. -/
noncomputable def popDist (N : ℕ) (a : ι → ℕ) (i : ι) : ℝ :=
  a i / N

/-- The **incentive-process kernel** with reproduction weights `p` on the population states with
`N` individuals. From the state `a`, with `ā = a / N`, it gives the weight `p_α(ā) ā_β` to the
state `a + i_{αβ}`, with one more individual of type `α` and one fewer of type `β`, for each pair
`α ≠ β`, and the weight `1 - ∑_{α ≠ β} p_α(ā) ā_β` to `a` itself; every other state gets `0`. If
`a` has no individual of type `β`, the count of type `β` stays `0` in `a + i_{αβ}` (counts are
truncated at `0`), and this term has weight `0`. When `a` has `N` individuals and `p(ā)` is a
probability vector, these weights are the transition probabilities of the incentive process: an
individual of type `α`, chosen with probability `p_α(ā)`, reproduces, and an individual chosen
uniformly dies.

Source: introduced here, for the incentive process of M. Harper and D. Fryer, "Stationary stability
for evolutionary dynamics in finite populations", Entropy 18 (2016) 316,
https://doi.org/10.3390/e18090316; numbering of arXiv:1311.0941v3 (the version read), Section 2.1,
Eq. (2), stated there for the incentive-proportionate selection probabilities of Eq. (1). -/
noncomputable def incentiveKernel (p : (ι → ℝ) → ι → ℝ) (N : ℕ) (a b : ι → ℕ) : ℝ :=
  (∑ α, ∑ β, if α ≠ β then
      (if b = a + Pi.single α 1 - Pi.single β 1 then p (popDist N a) α * popDist N a β else 0)
    else 0) +
  if b = a then 1 - ∑ α, ∑ β, (if α ≠ β then p (popDist N a) α * popDist N a β else 0) else 0

/-- The **Wright–Fisher kernel** with reproduction weights `p` on the population states with `N`
individuals: from the state `a`, the state `b` gets the multinomial weight
`N! / ∏_i b_i! · ∏_i p_i(a / N) ^ b_i` when `∑_i b_i = N`, and `0` otherwise
(`ProbabilityTheory.multinomialReal`). When `p(a / N)` is a probability vector, these are the
probabilities of the type counts of `N` independent draws from `p(a / N)`.

Source: introduced here, for the Wright–Fisher process of M. Harper and D. Fryer, "Stationary
stability for evolutionary dynamics in finite populations", Entropy 18 (2016) 316,
https://doi.org/10.3390/e18090316; numbering of arXiv:1311.0941v3 (the version read), Section 2.2,
Eq. (3), stated there for the incentive-proportionate selection probabilities of Eq. (1). -/
noncomputable def wrightFisherKernel (p : (ι → ℝ) → ι → ℝ) (N : ℕ) (a b : ι → ℕ) : ℝ :=
  ProbabilityTheory.multinomialReal N (p (popDist N a)) b

/-- The **one-step mean of the population distribution** under a kernel `T` on the population
states with `N` individuals: `E(a)_i = ∑_b (b_i / N) T(a, b)`, the sum over the states `b` with `N`
individuals, with `E(a) = 0` when `N = 0`. When `T(a, ·)` is a probability distribution on these
states, `E(a)` is the expected population distribution after one step.

Source: introduced here, for the expected distribution of M. Harper and D. Fryer, "Stationary
stability for evolutionary dynamics in finite populations", Entropy 18 (2016) 316,
https://doi.org/10.3390/e18090316; numbering of arXiv:1311.0941v3 (the version read), Section 3,
stated there for the incentive process, as a sum over the states adjacent to `a`. -/
noncomputable def expectedDist (T : (ι → ℕ) → (ι → ℕ) → ℝ) (N : ℕ) (a : ι → ℕ) (i : ι) : ℝ :=
  ∑ b ∈ piAntidiag univ N, (b i : ℝ) / N * T a b

/-- The **divergences** `D̂_d(x, y)`: `½ ∑_i (x_i - y_i)²` for `d = 0`, the relative entropy
`∑_i x_i (log x_i - log y_i)` for `d = 1` (`MathlibExt.Biology.Dynamics.Replicator.relEntropy`,
with `log 0 = 0` and `log x = log |x|`), and
`(1 / (1 - d)) ∑_i ((x_i ^ (2 - d) - y_i ^ (2 - d)) / (2 - d) - y_i ^ (1 - d) (x_i - y_i))` for
every other real `d`. The powers are real powers, with `0 ^ 0 = 1`, `0 ^ r = 0` for `r ≠ 0` and
`x ^ r = |x| ^ r cos(π r)` for `x < 0`, and a quotient by `0` is `0`, so at `d = 2` the first
quotient in each term is `0`.

Source: introduced here, for the distance functions of M. Harper and D. Fryer, "Stationary
stability for evolutionary dynamics in finite populations", Entropy 18 (2016) 316,
https://doi.org/10.3390/e18090316; numbering of arXiv:1311.0941v3 (the version read), Section 3,
Eq. (6), stated there for probability distributions and `0 ≤ d ≤ 1`. -/
noncomputable def divergence (d : ℝ) (x y : ι → ℝ) : ℝ :=
  if d = 0 then (∑ i, (x i - y i) ^ 2) / 2
  else if d = 1 then MathlibExt.Biology.Dynamics.Replicator.relEntropy x y
  else (∑ i, ((x i ^ (2 - d) - y i ^ (2 - d)) / (2 - d) - y i ^ (1 - d) * (x i - y i))) / (1 - d)

/-! ### The expected population distribution after one step -/

section Expected

variable {N : ℕ} {a : ι → ℕ}

-- The population distribution of a state with `N ≥ 1` individuals adds up to `1`.
theorem sum_popDist (hN : N ≠ 0) (ha : a ∈ piAntidiag univ N) : ∑ i, popDist N a i = 1 := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have hs : ∑ i, (a i : ℝ) = N := by exact_mod_cast (mem_piAntidiag.1 ha).1
  simp only [popDist, ← sum_div, hs, div_self hN']

omit [DecidableEq ι] in
-- If the rows of `M` add up to `1` and `∑_k φ_k(x) ≠ 0`, the reproduction weights at `x` add up
-- to `1`.
theorem sum_reproductionProb {φ : (ι → ℝ) → ι → ℝ} {M : Matrix ι ι ℝ}
    (hM : ∀ k, ∑ i, M k i = 1) {x : ι → ℝ} (hφ : ∑ k, φ x k ≠ 0) :
    ∑ i, reproductionProb φ M x i = 1 := by
  simp only [reproductionProb, ← sum_div]
  rw [sum_comm, div_eq_one_iff_eq hφ]
  exact sum_congr rfl fun k _ => by rw [← mul_sum, hM k, mul_one]

-- The move `a + i_{αβ}` stays among the states with `N` individuals when `a_β ≥ 1`.
private theorem move_mem (ha : a ∈ piAntidiag univ N) {α β : ι} (hαβ : α ≠ β) (hβ : a β ≠ 0) :
    a + Pi.single α 1 - Pi.single β 1 ∈ piAntidiag univ N := by
  rw [mem_piAntidiag] at ha ⊢
  refine ⟨?_, fun _ _ => mem_univ _⟩
  have hpt : ∀ j, (a + Pi.single α 1 - Pi.single β 1 : ι → ℕ) j + (Pi.single β 1 : ι → ℕ) j =
      a j + (Pi.single α 1 : ι → ℕ) j := by
    intro j
    simp only [Pi.sub_apply, Pi.add_apply]
    by_cases hj : j = β
    · subst hj
      simp only [Pi.single_eq_same, Pi.single_eq_of_ne hαβ.symm, add_zero]
      omega
    · simp [Pi.single_eq_of_ne hj]
  have h := congrArg (fun f : ι → ℕ => ∑ j, f j) (funext hpt)
  simp only [sum_add_distrib] at h
  rw [show ∑ j, (Pi.single β 1 : ι → ℕ) j = 1 by simp,
    show ∑ j, (Pi.single α 1 : ι → ℕ) j = 1 by simp, ha.1] at h
  simpa using h

omit [Fintype ι] in
-- The coordinates of the move `a + i_{αβ}` when `a_β ≥ 1`.
private theorem cast_move_apply {α β : ι} (hαβ : α ≠ β) (hβ : a β ≠ 0) (i : ι) :
    (((a + Pi.single α 1 - Pi.single β 1 : ι → ℕ) i : ℕ) : ℝ) =
      a i + (if i = α then 1 else 0) - (if i = β then 1 else 0) := by
  simp only [Pi.sub_apply, Pi.add_apply]
  by_cases hiβ : i = β
  · subst hiβ
    have : i ≠ α := hαβ.symm
    simp only [Pi.single_eq_same, Pi.single_eq_of_ne this, add_zero, ite_true, this, ite_false]
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hβ)]
    simp
  · by_cases hiα : i = α
    · subst hiα
      simp [hiβ]
    · simp [hiα, hiβ]

-- The contribution of one move to the expected population distribution.
private theorem sum_div_mul_move (ha : a ∈ piAntidiag univ N) {α β : ι} (hαβ : α ≠ β) (c : ℝ)
    (i : ι) :
    ∑ b ∈ piAntidiag univ N, (b i : ℝ) / N *
        (if b = a + Pi.single α 1 - Pi.single β 1 then c * popDist N a β else 0) =
      ((a i : ℝ) + (if i = α then 1 else 0) - (if i = β then 1 else 0)) / N *
        (c * popDist N a β) := by
  by_cases hβ : a β = 0
  · simp [popDist, hβ]
  · simp only [mul_ite, mul_zero]
    rw [sum_ite_eq' (piAntidiag univ N) _ _, ite_eq_left (move_mem ha hαβ hβ),
      cast_move_apply hαβ hβ]

-- `∑_{α ≠ β} f α β = ∑_α ∑_β f α β - ∑_α f α α`.
private theorem sum_sum_ite_ne (f : ι → ι → ℝ) :
    ∑ α, ∑ β, (if α ≠ β then f α β else 0) = ∑ α, ∑ β, f α β - ∑ α, f α α := by
  rw [eq_sub_iff_add_eq, ← sum_add_distrib]
  refine sum_congr rfl fun α _ => ?_
  rw [← add_sum_erase _ _ (mem_univ α), ← add_sum_erase _ _ (mem_univ α)]
  simp only [ne_eq, not_true_eq_false, ite_false, zero_add]
  rw [add_comm]
  congr 1
  exact sum_congr rfl fun β hβ => by rw [ite_eq_left (Ne.symm (ne_of_mem_erase hβ))]

-- The one-step mean of the incentive process, `E(ā)_i = ((N - 1) / N) ā_i + p_i(ā) / N`, at a state
-- with `N ≥ 1` individuals where the weights `p(ā)` add up to `1`.
theorem expectedDist_incentiveKernel {p : (ι → ℝ) → ι → ℝ} (hN : N ≠ 0)
    (ha : a ∈ piAntidiag univ N) (hp : ∑ i, p (popDist N a) i = 1) (i : ι) :
    expectedDist (incentiveKernel p N) N a i =
      ((N : ℝ) - 1) / N * popDist N a i + p (popDist N a) i / N := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have hx := sum_popDist hN ha
  set x := popDist N a with hxdef
  set q := p x
  have hai : (a i : ℝ) / N = x i := rfl
  -- the moves
  have hmoves : ∑ b ∈ piAntidiag univ N, (b i : ℝ) / N * (∑ α, ∑ β, if α ≠ β then
      (if b = a + Pi.single α 1 - Pi.single β 1 then q α * x β else 0) else 0) =
      ∑ α, ∑ β, if α ≠ β then
        ((a i : ℝ) + (if i = α then 1 else 0) - (if i = β then 1 else 0)) / N * (q α * x β)
      else 0 := by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun α _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun β _ => ?_
    by_cases hαβ : α = β
    · simp [hαβ]
    · simp only [ne_eq, hαβ, not_false_eq_true, ite_true]
      exact sum_div_mul_move ha hαβ (q α) i
  -- staying put
  have hstay : ∑ b ∈ piAntidiag univ N, (b i : ℝ) / N * (if b = a then
      1 - ∑ α, ∑ β, (if α ≠ β then q α * x β else 0) else 0) =
      x i * (1 - ∑ α, ∑ β, (if α ≠ β then q α * x β else 0)) := by
    simp only [mul_ite, mul_zero]
    rw [sum_ite_eq' (piAntidiag univ N) _ _, ite_eq_left ha]
    rfl
  have hsplit : ∀ α β, ((a i : ℝ) + (if i = α then 1 else 0) - (if i = β then 1 else 0)) / N *
      (q α * x β) = x i * (q α * x β) +
        ((if i = α then q α * x β else 0) - (if i = β then q α * x β else 0)) / N := by
    intro α β
    rw [← hai]
    split_ifs <;> field_simp <;> ring
  simp only [expectedDist, incentiveKernel, mul_add, sum_add_distrib]
  rw [hmoves, hstay]
  simp only [hsplit]
  set F : ι → ι → ℝ := fun α β => x i * (q α * x β) +
    ((if i = α then q α * x β else 0) - (if i = β then q α * x β else 0)) / N with hFdef
  change ∑ α, ∑ β, (if α ≠ β then F α β else 0) +
    x i * (1 - ∑ α, ∑ β, (if α ≠ β then q α * x β else 0)) = _
  have hqx : ∑ α, ∑ β, q α * x β = 1 := by
    simp only [← mul_sum, hx, mul_one, hp]
  have hA : ∑ α, ∑ β, (if i = α then q α * x β else 0) = q i := by
    have e : ∀ α, ∑ β, (if i = α then q α * x β else 0) = if i = α then q α else 0 := by
      intro α
      split_ifs
      · rw [← mul_sum, hx, mul_one]
      · simp
    simp only [e, sum_ite_eq, mem_univ, ite_true]
  have hB : ∑ α, ∑ β, (if i = β then q α * x β else 0) = x i := by
    simp only [sum_ite_eq, mem_univ, ite_true, ← sum_mul, hp, one_mul]
  have hF : ∑ α, ∑ β, F α β = x i + (q i - x i) / N := by
    simp only [hFdef, sum_add_distrib, ← mul_sum, ← sum_div, sum_sub_distrib, hA, hB, hx, hp,
      mul_one]
  have hFd : ∑ α, F α α = x i * ∑ α, q α * x α := by
    simp only [hFdef, sub_self, zero_div, add_zero, ← mul_sum]
  rw [sum_sum_ite_ne, sum_sum_ite_ne, hF, hFd, hqx]
  field_simp
  ring

-- The one-step mean of the Wright–Fisher process, `E(ā) = p(ā)`, when `N ≥ 1` and the weights
-- `p(ā)` add up to `1`.
theorem expectedDist_wrightFisherKernel {p : (ι → ℝ) → ι → ℝ} (hN : N ≠ 0)
    (hp : ∑ i, p (popDist N a) i = 1) (i : ι) :
    expectedDist (wrightFisherKernel p N) N a i = p (popDist N a) i := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  simp only [expectedDist, wrightFisherKernel, div_mul_eq_mul_div, ← sum_div]
  rw [ProbabilityTheory.sum_mul_multinomialReal_eq, hp, one_pow, mul_one,
    mul_div_cancel_left₀ _ hN']

omit [DecidableEq ι] in
-- `x = y` exactly when every divergence `D̂_d(x, y)`, `0 ≤ d ≤ 1`, vanishes.
private theorem eq_iff_forall_divergence_eq_zero (x y : ι → ℝ) :
    x = y ↔ ∀ d ∈ Set.Icc (0 : ℝ) 1, divergence d x y = 0 := by
  constructor
  · rintro rfl d -
    unfold divergence
    split_ifs
    · simp
    · simp [MathlibExt.Biology.Dynamics.Replicator.relEntropy_self]
    · simp
  · intro h
    have h0 := h 0 ⟨le_rfl, zero_le_one⟩
    simp only [divergence, ite_true, div_eq_zero_iff, two_ne_zero, or_false] at h0
    funext i
    have := (sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (x j - y j)).1 h0 i (mem_univ i)
    have : x i - y i = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 this
    linarith

/-- **ISS candidates and the expected next state.** Let `p` be reproduction weights, and `a` a
population state with `N ≥ 1` individuals and population distribution `ā = a / N`, at which the
weights `p(ā)` add up to `1`. Then:
1. for the incentive process, `E(ā) = ((N - 1) / N) ā + p(ā) / N`;
2. for the incentive process, the following are equivalent: `ā = p(ā)`, that is, `a` is an ISS
   candidate; `E(ā) = ā`; and `D̂_d(E(ā), ā) = 0` for every `0 ≤ d ≤ 1`;
3. for the Wright–Fisher process, `E(ā) = p(ā)`;
4. for the Wright–Fisher process, the same three conditions are equivalent.

Here `E(ā)` is the one-step mean of the population distribution (`expectedDist`) and `D̂_d` is
`divergence d`.

Source's version: for the selection probabilities `reproductionProb φ M` of an incentive `φ`
and a mutation matrix `M`.

Source: M. Harper and D. Fryer, "Stationary stability for evolutionary dynamics in finite
populations", Entropy 18 (2016) 316, https://doi.org/10.3390/e18090316; numbering of
arXiv:1311.0941v3 (the version read), Section 3, Propositions 1 (the first form) and 2; the
extension to any reproduction weights that add up to `1` is derived here. -/
theorem tfae_expectedDist {p : (ι → ℝ) → ι → ℝ} (hN : N ≠ 0) (ha : a ∈ piAntidiag univ N)
    (hp : ∑ i, p (popDist N a) i = 1) :
    expectedDist (incentiveKernel p N) N a =
        (fun i => ((N : ℝ) - 1) / N * popDist N a i + p (popDist N a) i / N) ∧
      List.TFAE [popDist N a = p (popDist N a),
        expectedDist (incentiveKernel p N) N a = popDist N a,
        ∀ d ∈ Set.Icc (0 : ℝ) 1,
          divergence d (expectedDist (incentiveKernel p N) N a) (popDist N a) = 0] ∧
      expectedDist (wrightFisherKernel p N) N a = p (popDist N a) ∧
      List.TFAE [popDist N a = p (popDist N a),
        expectedDist (wrightFisherKernel p N) N a = popDist N a,
        ∀ d ∈ Set.Icc (0 : ℝ) 1,
          divergence d (expectedDist (wrightFisherKernel p N) N a) (popDist N a) = 0] := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have hinc : expectedDist (incentiveKernel p N) N a =
      fun i => ((N : ℝ) - 1) / N * popDist N a i + p (popDist N a) i / N :=
    funext (expectedDist_incentiveKernel hN ha hp)
  have hwf : expectedDist (wrightFisherKernel p N) N a = p (popDist N a) :=
    funext (expectedDist_wrightFisherKernel hN hp)
  refine ⟨hinc, ?_, hwf, ?_⟩
  · tfae_have 1 ↔ 2 := by
      rw [hinc]
      constructor
      · intro h
        funext i
        rw [← h]
        field_simp
        ring
      · intro h
        funext i
        have := congrFun h i
        field_simp at this
        linarith
    tfae_have 2 ↔ 3 := eq_iff_forall_divergence_eq_zero _ _
    tfae_finish
  · tfae_have 1 ↔ 2 := by
      rw [hwf]
      exact eq_comm
    tfae_have 2 ↔ 3 := eq_iff_forall_divergence_eq_zero _ _
    tfae_finish

end Expected

/-! ### Stationary distributions of two-type populations -/

/-- `s` is a **stationary distribution** of a kernel `T` on the population states with `N`
individuals (the `a` with `∑_i a_i = N`): `s(a) ≥ 0` at every state, `∑_a s(a) = 1`, and
`∑_a s(a) T(a, b) = s(b)` at every state `b`.

Source: introduced here, for the stationary distributions of M. Harper and D. Fryer, "Stationary
stability for evolutionary dynamics in finite populations", Entropy 18 (2016) 316,
https://doi.org/10.3390/e18090316; numbering of arXiv:1311.0941v3 (the version read), Section 2.4,
stated there for the transition matrices of the processes, as `s = sT`. -/
def IsStationary (T : (ι → ℕ) → (ι → ℕ) → ℝ) (N : ℕ) (s : (ι → ℕ) → ℝ) : Prop :=
  (∀ a ∈ piAntidiag univ N, 0 ≤ s a) ∧ ∑ a ∈ piAntidiag univ N, s a = 1 ∧
    ∀ b ∈ piAntidiag univ N, ∑ a ∈ piAntidiag univ N, s a * T a b = s b

section TwoTypes

variable {N : ℕ}

private theorem twoState_mem {j : ℕ} (hj : j ≤ N) :
    (![j, N - j] : Fin 2 → ℕ) ∈ piAntidiag univ N := by
  rw [mem_piAntidiag]
  refine ⟨?_, fun _ _ => mem_univ _⟩
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  omega

-- The sum over the two-type states is a sum over `j = 0, …, N`.
private theorem sum_piAntidiag_fin_two (N : ℕ) (F : (Fin 2 → ℕ) → ℝ) :
    ∑ a ∈ piAntidiag univ N, F a = ∑ j ∈ range (N + 1), F ![j, N - j] := by
  symm
  refine sum_nbij' (fun j => ![j, N - j]) (fun a => a 0) (fun j hj => ?_) (fun a ha => ?_)
    (fun j _ => ?_) (fun a ha => ?_) (fun j _ => rfl)
  · exact twoState_mem (Nat.lt_succ_iff.1 (mem_range.1 hj))
  · rw [mem_piAntidiag, Fin.sum_univ_two] at ha
    rw [mem_range]
    omega
  · simp
  · rw [mem_piAntidiag, Fin.sum_univ_two] at ha
    funext i
    fin_cases i
    · simp
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      omega

private theorem vec_two_eq_iff {a b c d : ℕ} : (![a, b] : Fin 2 → ℕ) = ![c, d] ↔ a = c ∧ b = d := by
  constructor
  · intro h
    exact ⟨by simpa using congrFun h 0, by simpa using congrFun h 1⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem move_up_twoState (i : ℕ) :
    (![i, N - i] + Pi.single 0 1 - Pi.single 1 1 : Fin 2 → ℕ) = ![i + 1, N - i - 1] := by
  funext k
  fin_cases k <;> simp [Matrix.vecHead, Matrix.vecTail]

private theorem move_down_twoState (i : ℕ) :
    (![i, N - i] + Pi.single 1 1 - Pi.single 0 1 : Fin 2 → ℕ) = ![i - 1, N - i + 1] := by
  funext k
  fin_cases k <;> simp [Matrix.vecHead, Matrix.vecTail]

private theorem twoState_eq_move_up {i j : ℕ} (hj : j ≤ N) :
    (![j, N - j] : Fin 2 → ℕ) = ![i, N - i] + Pi.single 0 1 - Pi.single 1 1 ↔ j = i + 1 := by
  rw [move_up_twoState, vec_two_eq_iff]
  omega

private theorem twoState_eq_move_down {i j : ℕ} (hi : i ≤ N) (hj : j ≤ N) :
    (![j, N - j] : Fin 2 → ℕ) = ![i, N - i] + Pi.single 1 1 - Pi.single 0 1 ↔ j + 1 = i := by
  rw [move_down_twoState, vec_two_eq_iff]
  omega

private theorem twoState_eq_twoState {i j : ℕ} (hj : j ≤ N) :
    (![j, N - j] : Fin 2 → ℕ) = ![i, N - i] ↔ j = i := by
  rw [vec_two_eq_iff]
  omega

private theorem popDist_twoState (hN : N ≠ 0) {j : ℕ} (hj : j ≤ N) :
    popDist N (![j, N - j] : Fin 2 → ℕ) = ![(j : ℝ) / N, 1 - j / N] := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  funext k
  fin_cases k
  · simp [popDist]
  · simp only [popDist, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [Nat.cast_sub hj]
    field_simp

-- The weights of the moves up and down from the state `(j, N - j)`.
private noncomputable def up (p : (Fin 2 → ℝ) → Fin 2 → ℝ) (N j : ℕ) : ℝ :=
  p (popDist N ![j, N - j]) 0 * popDist N (![j, N - j] : Fin 2 → ℕ) 1

private noncomputable def down (p : (Fin 2 → ℝ) → Fin 2 → ℝ) (N j : ℕ) : ℝ :=
  p (popDist N ![j, N - j]) 1 * popDist N (![j, N - j] : Fin 2 → ℕ) 0

private theorem down_zero (p : (Fin 2 → ℝ) → Fin 2 → ℝ) : down p N 0 = 0 := by
  simp [down, popDist]

private theorem up_self (p : (Fin 2 → ℝ) → Fin 2 → ℝ) : up p N N = 0 := by
  simp [up, popDist]

-- The incentive process of two types is a birth–death chain on `j = 0, …, N`.
private theorem incentiveKernel_twoState (p : (Fin 2 → ℝ) → Fin 2 → ℝ) {i j : ℕ} (hi : i ≤ N)
    (hj : j ≤ N) :
    incentiveKernel p N ![i, N - i] ![j, N - j] =
      (if j = i + 1 then up p N i else 0) + (if j + 1 = i then down p N i else 0) +
        (if j = i then 1 - up p N i - down p N i else 0) := by
  simp only [incentiveKernel, Fin.sum_univ_two, ne_eq, not_true_eq_false, ite_false,
    zero_ne_one, one_ne_zero, not_false_eq_true, ite_true, zero_add, add_zero]
  simp only [twoState_eq_move_up hj, twoState_eq_move_down hi hj, twoState_eq_twoState hj]
  unfold up down
  split_ifs <;> ring

-- Stationarity at the state `(j, N - j)`.
private theorem sum_mul_incentiveKernel_twoState (p : (Fin 2 → ℝ) → Fin 2 → ℝ)
    (s : (Fin 2 → ℕ) → ℝ) {j : ℕ} (hj : j ≤ N) :
    ∑ a ∈ piAntidiag univ N, s a * incentiveKernel p N a ![j, N - j] =
      (if 0 < j then s ![j - 1, N - (j - 1)] * up p N (j - 1) else 0) +
        s ![j, N - j] * (1 - up p N j - down p N j) +
        (if j < N then s ![j + 1, N - (j + 1)] * down p N (j + 1) else 0) := by
  rw [sum_piAntidiag_fin_two]
  rw [sum_congr rfl fun i hi => by
    rw [incentiveKernel_twoState p (Nat.lt_succ_iff.1 (mem_range.1 hi)) hj]]
  simp only [mul_add, sum_add_distrib, mul_ite, mul_zero]
  have hA : ∑ i ∈ range (N + 1), (if j = i + 1 then s ![i, N - i] * up p N i else 0) =
      if 0 < j then s ![j - 1, N - (j - 1)] * up p N (j - 1) else 0 := by
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · subst h0
      simp
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      simp only [add_left_inj, Nat.add_sub_cancel, hpos, ite_true]
      rw [sum_ite_eq (range (N + 1)) j', ite_eq_left (mem_range.2 (by omega))]
  have hB : ∑ i ∈ range (N + 1), (if j + 1 = i then s ![i, N - i] * down p N i else 0) =
      if j < N then s ![j + 1, N - (j + 1)] * down p N (j + 1) else 0 := by
    rw [sum_ite_eq (range (N + 1)) (j + 1)]
    by_cases hjN : j < N
    · rw [ite_eq_left (mem_range.2 (by omega)), ite_eq_left hjN]
    · rw [ite_eq_right (by rw [mem_range]; omega), ite_eq_right hjN]
  have hC : ∑ i ∈ range (N + 1),
      (if j = i then s ![i, N - i] * (1 - up p N i - down p N i) else 0) =
      s ![j, N - j] * (1 - up p N j - down p N j) := by
    rw [sum_ite_eq (range (N + 1)) j, ite_eq_left (mem_range.2 (by omega))]
  rw [hA, hB, hC]
  ring

-- Detailed balance: a stationary distribution of the two-type incentive process balances the
-- flows between neighbouring states.
private theorem detailedBalance {p : (Fin 2 → ℝ) → Fin 2 → ℝ} {s : (Fin 2 → ℕ) → ℝ}
    (hs : IsStationary (incentiveKernel p N) N s) :
    ∀ j < N, s ![j, N - j] * up p N j = s ![j + 1, N - (j + 1)] * down p N (j + 1) := by
  intro j
  induction j with
  | zero =>
    intro hN
    have h := hs.2.2 _ (twoState_mem (Nat.zero_le N))
    rw [sum_mul_incentiveKernel_twoState p s (Nat.zero_le N)] at h
    simp only [lt_irrefl, ite_false, zero_add, hN, ite_true, down_zero] at h
    linarith
  | succ j ih =>
    intro hjN
    have h := hs.2.2 _ (twoState_mem hjN.le)
    rw [sum_mul_incentiveKernel_twoState p s hjN.le] at h
    simp only [Nat.succ_pos, ite_true, Nat.add_sub_cancel, hjN] at h
    have := ih (by omega)
    linarith

-- With positive flows between neighbours, a stationary distribution is positive.
private theorem pos_of_isStationary {p : (Fin 2 → ℝ) → Fin 2 → ℝ} {s : (Fin 2 → ℕ) → ℝ}
    (hs : IsStationary (incentiveKernel p N) N s) (hup : ∀ j < N, 0 < up p N j)
    (hdown : ∀ j < N, 0 < down p N (j + 1)) : ∀ j ≤ N, 0 < s ![j, N - j] := by
  have hdb := detailedBalance hs
  have hnn : ∀ j ≤ N, 0 ≤ s ![j, N - j] := fun j hj => hs.1 _ (twoState_mem hj)
  -- positivity spreads between neighbours
  have hstep : ∀ j < N, (0 < s ![j, N - j] ↔ 0 < s ![j + 1, N - (j + 1)]) := by
    intro j hj
    have h := hdb j hj
    constructor
    · intro h0
      have : 0 < s ![j + 1, N - (j + 1)] * down p N (j + 1) := by
        rw [← h]
        exact mul_pos h0 (hup j hj)
      exact pos_of_mul_pos_left this (hdown j hj).le
    · intro h1
      have : 0 < s ![j, N - j] * up p N j := by
        rw [h]
        exact mul_pos h1 (hdown j hj)
      exact pos_of_mul_pos_left this (hup j hj).le
  have hall : ∀ j ≤ N, (0 < s ![j, N - j] ↔ 0 < s ![0, N - 0]) := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      rw [← ih (by omega), hstep j (by omega)]
  have h0 : 0 < s ![0, N - 0] := by
    by_contra hcon
    have hzero : ∀ j ≤ N, s ![j, N - j] = 0 := fun j hj =>
      le_antisymm (not_lt.1 fun h => hcon ((hall j hj).1 h)) (hnn j hj)
    have hsum := hs.2.1
    rw [sum_piAntidiag_fin_two, sum_eq_zero fun j hj =>
      hzero j (Nat.lt_succ_iff.1 (mem_range.1 hj))] at hsum
    exact zero_ne_one hsum
  exact fun j hj => (hall j hj).2 h0

/-- **Two-type stationary maxima and interior minima nearly solve `ā = p(ā)`.** Let `p` be
reproduction weights on two types such that, at the population distributions `(x, 1 - x)` with
`0 ≤ x ≤ 1`, `p_0(x, 1 - x) + p_1(x, 1 - x) = 1`, and `p_0(x, 1 - x)` is continuous in `x` and
lies in `(0, 1)`. For every `ε > 0` there is `N₀` such that for every
`N > N₀` and every stationary distribution `s` of the incentive process with `N` individuals
(`IsStationary`), the population distribution `ā` of a state `a = (j, N - j)` satisfies
`|p_i(ā) - ā_i| < ε` for both types `i` whenever
* `0 < j < N` and `s` has a local maximum or a local minimum at `a`, compared with the states
  `(j - 1, N - j + 1)` and `(j + 1, N - j - 1)`, or
* `j = 0` and `s(0, N) ≥ s(1, N - 1)`, or `j = N` and `s(N, 0) ≥ s(N - 1, 1)`.

Source's version: for a continuous incentive and mutation matrix and sufficiently large `N`, local
maxima and minima of the stationary distribution of the incentive process on two types are local
minima of `D̂_d(E(ā), ā)` for `0 ≤ d < 1`, and interior extrema are local minima of
`D̂_1(E(ā), ā)`.

Source: derived here, after Lemma 1 and the proof of Theorem 1 of M. Harper and D. Fryer,
"Stationary stability for evolutionary dynamics in finite populations", Entropy 18 (2016) 316,
https://doi.org/10.3390/e18090316; numbering of arXiv:1311.0941v3 (the version read), Section 4. -/
theorem abs_reproductionProb_sub_lt_of_isStationary {p : (Fin 2 → ℝ) → Fin 2 → ℝ}
    (hsum : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∑ i, p ![x, 1 - x] i = 1)
    (hcont : ContinuousOn (fun x => p ![x, 1 - x] 0) (Set.Icc 0 1))
    (hpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < p ![x, 1 - x] 0 ∧ p ![x, 1 - x] 0 < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N, N₀ < N → ∀ s, IsStationary (incentiveKernel p N) N s →
      (∀ j, 0 < j → j < N →
        (s ![j - 1, N - (j - 1)] ≤ s ![j, N - j] ∧ s ![j + 1, N - (j + 1)] ≤ s ![j, N - j] ∨
          s ![j, N - j] ≤ s ![j - 1, N - (j - 1)] ∧ s ![j, N - j] ≤ s ![j + 1, N - (j + 1)]) →
        ∀ i, |p (popDist N ![j, N - j]) i - popDist N ![j, N - j] i| < ε) ∧
      (s ![1, N - 1] ≤ s ![0, N] → ∀ i, |p (popDist N ![0, N]) i - popDist N ![0, N] i| < ε) ∧
      (s ![N - 1, 1] ≤ s ![N, 0] → ∀ i, |p (popDist N ![N, 0]) i - popDist N ![N, 0] i| < ε) := by
  set g : ℝ → ℝ := fun x => p ![x, 1 - x] 0 with hgdef
  obtain ⟨δ, hδ, hδg⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hcont) (ε / 2) (half_pos hε)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max (2 / ε) (1 / δ))
  refine ⟨N₀, fun N hN s hs => ?_⟩
  have hN0 : N ≠ 0 := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN0
  have hNgt : max (2 / ε) (1 / δ) < N := lt_trans hN₀ (by exact_mod_cast hN)
  have hNε : 1 / (N : ℝ) < ε / 2 := by
    have h := lt_of_le_of_lt (le_max_left _ _) hNgt
    rw [div_lt_iff₀ hε] at h
    rw [div_lt_iff₀ hNpos]
    linarith
  have hNδ : 1 / (N : ℝ) < δ := by
    have h := lt_of_le_of_lt (le_max_right _ _) hNgt
    rw [div_lt_iff₀ hδ] at h
    rw [div_lt_iff₀ hNpos]
    linarith
  have hX : ∀ j ≤ N, (j : ℝ) / N ∈ Set.Icc (0 : ℝ) 1 := fun j hj =>
    ⟨by positivity, (div_le_one hNpos).2 (by exact_mod_cast hj)⟩
  have hp0 : ∀ j ≤ N, p (popDist N ![j, N - j]) 0 = g (j / N) := fun j hj => by
    rw [popDist_twoState hN0 hj]
  have hp1 : ∀ j ≤ N, p (popDist N ![j, N - j]) 1 = 1 - g (j / N) := fun j hj => by
    have h := hsum _ (hX j hj)
    rw [Fin.sum_univ_two] at h
    rw [popDist_twoState hN0 hj, hgdef]
    linarith
  have hd0 : ∀ j ≤ N, popDist N (![j, N - j] : Fin 2 → ℕ) 0 = j / N := fun j hj => by
    rw [popDist_twoState hN0 hj]
    rfl
  have hd1 : ∀ j ≤ N, popDist N (![j, N - j] : Fin 2 → ℕ) 1 = 1 - j / N := fun j hj => by
    rw [popDist_twoState hN0 hj]
    rfl
  have hup : ∀ j ≤ N, up p N j = g (j / N) * (1 - j / N) := fun j hj => by
    rw [up, hp0 j hj, hd1 j hj]
  have hdown : ∀ j ≤ N, down p N j = (1 - g (j / N)) * (j / N) := fun j hj => by
    rw [down, hp1 j hj, hd0 j hj]
  have hgpos : ∀ j ≤ N, 0 < g (j / N) ∧ g (j / N) < 1 := fun j hj => hpos _ (hX j hj)
  have hspos := pos_of_isStationary hs
    (fun j hj => by
      rw [hup j hj.le]
      have h1 : (j : ℝ) / N < 1 := (div_lt_one hNpos).2 (by exact_mod_cast hj)
      exact mul_pos (hgpos j hj.le).1 (by linarith))
    (fun j hj => by
      rw [hdown (j + 1) hj]
      exact mul_pos (by linarith [(hgpos (j + 1) hj).2]) (by positivity))
  have hdb := detailedBalance hs
  have hclose : ∀ j ≤ N, |g (j / N) - j / N| < ε →
      ∀ i, |p (popDist N ![j, N - j]) i - popDist N ![j, N - j] i| < ε := by
    intro j hj h
    rw [Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · rw [hp0 j hj, hd0 j hj]
      exact h
    · rw [hp1 j hj, hd1 j hj, show 1 - g (j / N) - (1 - j / N) = -(g (j / N) - j / N) by ring,
        abs_neg]
      exact h
  have hnear : ∀ j, j + 1 ≤ N → |g ((j + 1 : ℕ) / N) - g (j / N)| < ε / 2 := by
    intro j hj
    have h := hδg _ (hX _ hj) _ (hX j (by omega)) (by
      rw [Real.dist_eq, Nat.cast_succ, add_div, add_sub_cancel_left,
        abs_of_pos (by positivity)]
      exact hNδ)
    rwa [Real.dist_eq] at h
  have hmul : ∀ a t : ℝ, |a| < ε / 2 → 0 ≤ t → t ≤ 1 → |a * t| < ε / 2 :=
    fun a t ha ht0 ht1 => by
      rw [abs_mul, abs_of_nonneg ht0]
      calc |a| * t ≤ |a| * 1 := mul_le_mul_of_nonneg_left ht1 (abs_nonneg a)
        _ = |a| := mul_one _
        _ < ε / 2 := ha
  refine ⟨fun j hj0 hjN hext => ?_, fun h0 => ?_, fun hN1 => ?_⟩
  · -- an interior local extremum at `j = k + 1`
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hext
    have hk2 : k + 1 + 1 ≤ N := hjN
    have hs1 := hspos (k + 1) hjN.le
    have hdb0 := hdb k (by omega)
    have hdb1 := hdb (k + 1) hjN
    rw [hup k (by omega), hdown (k + 1) hjN.le] at hdb0
    rw [hup (k + 1) hjN.le, hdown (k + 1 + 1) hk2] at hdb1
    have hg1 := hgpos (k + 1) hjN.le
    have hg2 := hgpos (k + 1 + 1) hk2
    have hg0 := hgpos k (by omega)
    have hxk := hX k (by omega)
    have hxk2 := hX (k + 1 + 1) hk2
    have hP := hmul _ _ (hnear (k + 1) hk2) hxk2.1 hxk2.2
    have hQ := hmul (g (k / N) - g ((k + 1 : ℕ) / N)) (1 - k / N)
      (by rw [abs_sub_comm]; exact hnear k hjN.le) (by linarith [hxk.2]) (by linarith [hxk.1])
    have e1 : ((k + 1 + 1 : ℕ) : ℝ) / N = ((k + 1 : ℕ) : ℝ) / N + 1 / N := by
      push_cast
      ring
    have e2 : (k : ℝ) / N = ((k + 1 : ℕ) : ℝ) / N - 1 / N := by
      push_cast
      ring
    have hNinv : (0 : ℝ) < 1 / N := by positivity
    apply hclose (k + 1) hjN.le
    rw [abs_lt]
    generalize g (((k + 1 + 1 : ℕ) : ℝ) / N) = gp at *
    generalize g (((k + 1 : ℕ) : ℝ) / N) = g1 at *
    generalize g ((k : ℝ) / N) = g0 at *
    rw [e1] at hdb1 hP
    rw [e2] at hdb0 hQ
    generalize ((k + 1 : ℕ) : ℝ) / N = x at *
    generalize (1 : ℝ) / N = h at *
    have hg1h : 0 ≤ g1 * h := mul_nonneg hg1.1.le hNinv.le
    have hg1h' : g1 * h ≤ h := by nlinarith [hg1.2]
    rcases hext with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
    · -- a local maximum
      have hD : 0 ≤ (1 - gp) * (x + h) := mul_nonneg (by linarith [hg2.2]) (by linarith [hxk2.1])
      have hU : 0 ≤ g0 * (1 - (x - h)) := mul_nonneg hg0.1.le (by linarith [hxk.2])
      have i1 : g1 * (1 - x) ≤ (1 - gp) * (x + h) := by
        refine le_of_mul_le_mul_left ?_ hs1
        rw [hdb1]
        exact mul_le_mul_of_nonneg_right hhi hD
      have i2 : (1 - g1) * x ≤ g0 * (1 - (x - h)) := by
        refine le_of_mul_le_mul_left ?_ hs1
        rw [← hdb0]
        exact mul_le_mul_of_nonneg_right hlo hU
      have a1 := abs_lt.1 hP
      have a2 := abs_lt.1 hQ
      constructor <;> nlinarith
    · -- a local minimum
      have hD : 0 ≤ (1 - gp) * (x + h) := mul_nonneg (by linarith [hg2.2]) (by linarith [hxk2.1])
      have hU : 0 ≤ g0 * (1 - (x - h)) := mul_nonneg hg0.1.le (by linarith [hxk.2])
      have i1 : (1 - gp) * (x + h) ≤ g1 * (1 - x) := by
        refine le_of_mul_le_mul_left ?_ hs1
        rw [hdb1]
        exact mul_le_mul_of_nonneg_right hhi hD
      have i2 : g0 * (1 - (x - h)) ≤ (1 - g1) * x := by
        refine le_of_mul_le_mul_left ?_ hs1
        rw [← hdb0]
        exact mul_le_mul_of_nonneg_right hlo hU
      have a1 := abs_lt.1 hP
      have a2 := abs_lt.1 hQ
      constructor <;> nlinarith
  · -- a local maximum at `(0, N)`
    have e0 : (![0, N] : Fin 2 → ℕ) = ![0, N - 0] := by simp
    rw [e0]
    rw [e0] at h0
    have hs0 := hspos 0 (Nat.zero_le N)
    have h := hdb 0 (Nat.pos_of_ne_zero hN0)
    rw [hup 0 (Nat.zero_le N), hdown (0 + 1) (by omega)] at h
    have hg := hgpos 0 (Nat.zero_le N)
    have hg1 := hgpos (0 + 1) (by omega)
    have i1 : g ((0 : ℕ) / N) * (1 - (0 : ℕ) / N) ≤
        (1 - g ((0 + 1 : ℕ) / N)) * ((0 + 1 : ℕ) / N) := by
      refine le_of_mul_le_mul_left ?_ hs0
      rw [h]
      exact mul_le_mul_of_nonneg_right h0 (mul_nonneg (by linarith [hg1.2]) (by positivity))
    apply hclose 0 (Nat.zero_le N)
    simp only [Nat.cast_zero, zero_div, sub_zero, mul_one, zero_add, Nat.cast_one] at i1 ⊢
    rw [abs_lt]
    have : (1 - g (1 / N)) * (1 / N) ≤ 1 / N := by
      have h1 : (0 : ℝ) < 1 / N := by positivity
      nlinarith [hg1.1]
    simp only [Nat.cast_zero, zero_div] at hg
    constructor <;> linarith [hg.1]
  · -- a local maximum at `(N, 0)`
    obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
    have eN : (![k + 1, 0] : Fin 2 → ℕ) = ![k + 1, k + 1 - (k + 1)] := by simp
    have eN1 : (![k + 1 - 1, 1] : Fin 2 → ℕ) = ![k, k + 1 - k] := by
      rw [vec_two_eq_iff]
      omega
    rw [eN]
    rw [eN, eN1] at hN1
    have hsN := hspos (k + 1) le_rfl
    have h := hdb k (by omega)
    rw [hup k (by omega), hdown (k + 1) le_rfl] at h
    have hg := hgpos (k + 1) le_rfl
    have hgk := hgpos k (by omega)
    have hxk := hX k (by omega)
    have i1 : (1 - g ((k + 1 : ℕ) / (k + 1 : ℕ))) * ((k + 1 : ℕ) / (k + 1 : ℕ)) ≤
        g (k / (k + 1 : ℕ)) * (1 - k / (k + 1 : ℕ)) := by
      refine le_of_mul_le_mul_left ?_ hsN
      rw [← h]
      exact mul_le_mul_of_nonneg_right hN1 (mul_nonneg hgk.1.le (by linarith [hxk.2]))
    apply hclose (k + 1) le_rfl
    have hk : ((k + 1 : ℕ) : ℝ) / (k + 1 : ℕ) = 1 := div_self (by positivity)
    have hk' : 1 - (k : ℝ) / (k + 1 : ℕ) = 1 / (k + 1 : ℕ) := by
      push_cast
      field_simp
      ring
    rw [hk] at i1 hg ⊢
    rw [hk'] at i1
    rw [abs_lt]
    have : g (k / (k + 1 : ℕ)) * (1 / (k + 1 : ℕ)) ≤ 1 / (k + 1 : ℕ) := by
      have h1 : (0 : ℝ) < 1 / (k + 1 : ℕ) := by positivity
      nlinarith [hgk.2]
    constructor <;> linarith [hg.2]


-- The positivity of the moves up and down, from the hypotheses of
-- `abs_reproductionProb_sub_lt_of_isStationary`.
private theorem up_pos_down_pos {p : (Fin 2 → ℝ) → Fin 2 → ℝ} (hN : N ≠ 0)
    (hsum : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∑ i, p ![x, 1 - x] i = 1)
    (hpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < p ![x, 1 - x] 0 ∧ p ![x, 1 - x] 0 < 1) :
    (∀ j < N, 0 < up p N j) ∧ ∀ j < N, 0 < down p N (j + 1) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hX : ∀ j ≤ N, (j : ℝ) / N ∈ Set.Icc (0 : ℝ) 1 := fun j hj =>
    ⟨by positivity, (div_le_one hNpos).2 (by exact_mod_cast hj)⟩
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · have h1 : (j : ℝ) / N < 1 := (div_lt_one hNpos).2 (by exact_mod_cast hj)
    rw [up, popDist_twoState hN hj.le]
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact mul_pos (hpos _ (hX j hj.le)).1 (by linarith)
  · have h := hsum _ (hX (j + 1) hj)
    have h0 := (hpos _ (hX (j + 1) hj)).2
    rw [Fin.sum_univ_two] at h
    rw [down, popDist_twoState hN hj]
    simp only [Matrix.cons_val_zero]
    exact mul_pos (by linarith) (by positivity)

-- A stationary distribution in product form, for positive moves up and down.
private theorem exists_isStationary_two {p : (Fin 2 → ℝ) → Fin 2 → ℝ}
    (hup : ∀ j < N, 0 < up p N j) (hdown : ∀ j < N, 0 < down p N (j + 1)) :
    ∃ s, IsStationary (incentiveKernel p N) N s := by
  let θ : ℕ → ℝ := fun j => ∏ i ∈ range j, up p N i / down p N (i + 1)
  have hθ_succ : ∀ j, θ (j + 1) = θ j * (up p N j / down p N (j + 1)) := fun j =>
    prod_range_succ _ j
  have hθpos : ∀ j ≤ N, 0 < θ j := fun j hj => prod_pos fun i hi =>
    div_pos (hup i (by have := mem_range.1 hi; omega)) (hdown i (by have := mem_range.1 hi; omega))
  have hθdb : ∀ j < N, θ j * up p N j = θ (j + 1) * down p N (j + 1) := fun j hj => by
    rw [hθ_succ, mul_assoc, div_mul_cancel₀ _ (hdown j hj).ne']
  set Z := ∑ j ∈ range (N + 1), θ j with hZ
  have hZpos : 0 < Z := sum_pos (fun j hj => hθpos j (Nat.lt_succ_iff.1 (mem_range.1 hj)))
    ⟨0, mem_range.2 (Nat.succ_pos N)⟩
  refine ⟨fun a => θ (a 0) / Z, ⟨fun a ha => ?_, ?_, fun b hb => ?_⟩⟩
  · have : a 0 ≤ N := by
      rw [mem_piAntidiag, Fin.sum_univ_two] at ha
      omega
    exact (div_pos (hθpos _ this) hZpos).le
  · rw [sum_piAntidiag_fin_two, ← sum_div, div_eq_one_iff_eq hZpos.ne']
    exact sum_congr rfl fun j _ => by simp
  · obtain ⟨j, hj, rfl⟩ : ∃ j ≤ N, b = ![j, N - j] := by
      refine ⟨b 0, ?_, ?_⟩
      · rw [mem_piAntidiag, Fin.sum_univ_two] at hb
        omega
      · rw [mem_piAntidiag, Fin.sum_univ_two] at hb
        funext i
        fin_cases i
        · simp
        · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          omega
    rw [sum_mul_incentiveKernel_twoState p _ hj]
    simp only [Matrix.cons_val_zero]
    have hA : (if 0 < j then θ (j - 1) / Z * up p N (j - 1) else 0) = θ j / Z * down p N j := by
      rcases Nat.eq_zero_or_pos j with h0 | hpos
      · subst h0
        simp [down_zero]
      · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
        rw [ite_eq_left hpos, Nat.add_sub_cancel, div_mul_eq_mul_div, div_mul_eq_mul_div,
          hθdb k (by omega)]
    have hB : (if j < N then θ (j + 1) / Z * down p N (j + 1) else 0) = θ j / Z * up p N j := by
      by_cases hjN : j < N
      · rw [ite_eq_left hjN, div_mul_eq_mul_div, div_mul_eq_mul_div, ← hθdb j hjN]
      · have hjN' : j = N := by omega
        subst hjN'
        rw [ite_eq_right hjN, up_self, mul_zero]
    rw [hA, hB]
    ring

/-- **A stationary maximum that is not a local minimum of `D̂_0`.** Let `p` be the
incentive-proportionate reproduction weights of the replicator incentive `φ_i(x) = x_i (A x)_i` of
the game `A = [[1, 2], [3, 1]]` with the mutation matrix
`M = [[999/1000, 1/1000], [1/1000, 999/1000]]`, and consider the incentive process with `N = 12`
individuals. It has a stationary distribution, and every stationary distribution `s` satisfies
`s(2, 10) < s(3, 9)` and `s(4, 8) < s(3, 9)`, while `D̂_0(E(ā), ā)` is smaller at the state
`(4, 8)` than at the state `(3, 9)`.

Source: derived here, for the game, incentive and mutation rate of Figure 4 of M. Harper and
D. Fryer, "Stationary stability for evolutionary dynamics in finite populations", Entropy 18
(2016) 316, https://doi.org/10.3390/e18090316; numbering of arXiv:1311.0941v3 (the version read),
Section 4, which takes `N = 100`. -/
theorem isStationary_lt_and_divergence_lt :
    let p := reproductionProb (fun x i => x i * Matrix.mulVec !![1, 2; 3, 1] x i)
      !![999 / 1000, 1 / 1000; 1 / 1000, 999 / 1000]
    (∃ s, IsStationary (incentiveKernel p 12) 12 s) ∧
      ∀ s, IsStationary (incentiveKernel p 12) 12 s →
        s ![2, 10] < s ![3, 9] ∧ s ![4, 8] < s ![3, 9] ∧
          divergence 0 (expectedDist (incentiveKernel p 12) 12 ![4, 8]) (popDist 12 ![4, 8]) <
            divergence 0 (expectedDist (incentiveKernel p 12) 12 ![3, 9])
              (popDist 12 ![3, 9]) := by
  intro p
  have hp : ∀ y : ℝ, p ![y, 1 - y] 0 =
      (y * (2 - y) * (999 / 1000) + (1 - y) * (1 + 2 * y) * (1 / 1000)) /
        (y * (2 - y) + (1 - y) * (1 + 2 * y)) ∧
      p ![y, 1 - y] 1 =
      (y * (2 - y) * (1 / 1000) + (1 - y) * (1 + 2 * y) * (999 / 1000)) /
        (y * (2 - y) + (1 - y) * (1 + 2 * y)) := by
    intro y
    simp only [p, reproductionProb, Fin.sum_univ_two, Matrix.mulVec, dotProduct,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply, Matrix.cons_val',
      Matrix.empty_val', Matrix.cons_val_fin_one]
    constructor <;> ring
  have hden : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 < y * (2 - y) + (1 - y) * (1 + 2 * y) := by
    rintro y ⟨h0, h1⟩
    nlinarith
  have hsum : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∑ i, p ![x, 1 - x] i = 1 := by
    intro y hy
    rw [Fin.sum_univ_two, (hp y).1, (hp y).2, ← add_div, div_eq_one_iff_eq (hden y hy).ne']
    ring
  have hpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < p ![x, 1 - x] 0 ∧ p ![x, 1 - x] 0 < 1 := by
    intro y hy
    have hd := hden y hy
    obtain ⟨h0, h1⟩ := hy
    rw [(hp y).1]
    constructor
    · apply div_pos _ hd
      nlinarith
    · rw [div_lt_one hd]
      nlinarith
  obtain ⟨hup, hdown⟩ := up_pos_down_pos (N := 12) (by norm_num) hsum hpos
  refine ⟨exists_isStationary_two hup hdown, fun s hs => ?_⟩
  have hspos := pos_of_isStationary hs hup hdown
  have hdb := detailedBalance hs
  have hval : ∀ j ≤ 12, p (popDist 12 ![j, 12 - j]) = p ![(j : ℝ) / 12, 1 - (j : ℝ) / 12] := by
    intro j hj
    rw [popDist_twoState (by norm_num) hj]
    norm_num
  have hu : ∀ j ≤ 12, up p 12 j = p ![(j : ℝ) / 12, 1 - (j : ℝ) / 12] 0 * (1 - (j : ℝ) / 12) := by
    intro j hj
    rw [up, hval j hj, popDist_twoState (by norm_num) hj]
    norm_num
  have hd : ∀ j ≤ 12, down p 12 j = p ![(j : ℝ) / 12, 1 - (j : ℝ) / 12] 1 * ((j : ℝ) / 12) := by
    intro j hj
    rw [down, hval j hj, popDist_twoState (by norm_num) hj]
    norm_num
  have hdb2 := hdb 2 (by norm_num)
  have hdb3 := hdb 3 (by norm_num)
  have hs2 := hspos 2 (by norm_num)
  have hs3 := hspos 3 (by norm_num)
  rw [hu 2 (by norm_num), hd 3 (by norm_num), (hp _).1, (hp _).2] at hdb2
  rw [hu 3 (by norm_num), hd 4 (by norm_num), (hp _).1, (hp _).2] at hdb3
  norm_num at hdb2 hdb3 hs2 hs3
  refine ⟨?_, ?_, ?_⟩
  · change s ![2, 12 - 2] < s ![3, 12 - 3]
    norm_num
    nlinarith
  · change s ![4, 12 - 4] < s ![3, 12 - 3]
    norm_num
    nlinarith
  · have e3 : (![3, 9] : Fin 2 → ℕ) = ![3, 12 - 3] := rfl
    have e4 : (![4, 8] : Fin 2 → ℕ) = ![4, 12 - 4] := rfl
    have m3 := twoState_mem (N := 12) (j := 3) (by norm_num)
    have m4 := twoState_mem (N := 12) (j := 4) (by norm_num)
    rw [e3, e4]
    have E3 := expectedDist_incentiveKernel (p := p) (by norm_num) m3 (by
      rw [popDist_twoState (by norm_num) (by norm_num)]
      exact hsum _ ⟨by norm_num, by norm_num⟩)
    have E4 := expectedDist_incentiveKernel (p := p) (by norm_num) m4 (by
      rw [popDist_twoState (by norm_num) (by norm_num)]
      exact hsum _ ⟨by norm_num, by norm_num⟩)
    simp only [divergence, ite_true, Fin.sum_univ_two, E3, E4]
    rw [hval 3 (by norm_num), hval 4 (by norm_num), popDist_twoState (by norm_num) (by norm_num),
      popDist_twoState (by norm_num) (by norm_num), (hp _).1, (hp _).2, (hp _).1, (hp _).2]
    norm_num

end TwoTypes

end Domains.Biology.Dynamics.IncentiveProcess
