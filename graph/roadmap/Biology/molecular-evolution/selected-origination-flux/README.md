# Selected origination flux and its weak-selection limit

Let the effective and census sizes both be a positive integer $N$, with
$2N$ gene copies. Suppose each copy mutates with probability $u\in[0,1]$
per generation. Assign each new mutation the single-copy fixation
probability from the Wright–Fisher diffusion with real genic selection
coefficient $s$. The expected number of new mutations per generation
that eventually fix is

$$J_N(s)=u F(4Ns)\,C(s),\qquad
F(S)=\frac{S}{1-e^{-S}},\qquad C(s)=\frac{1-e^{-2s}}{2s},$$

where each factor is defined to be one at zero. For fixed real $S$ and
$s=S/(4N)$, the flux tends to $uF(S)$ as $N$ grows.

## Idea

Count a successful mutation in the generation when it first appears, even
if fixation takes many generations. This is the same timing convention as
in the [neutral origin count](../neutral-substitution-expected-eventual-fixer-ori.md).
It gives a mean, not a Poisson law for the times of completed substitutions.

The two factors answer different questions. $F$ compares the model rate
with the neutral rate. $C$ measures the effect of starting at one whole
copy rather than taking the weak-selection limit. The limit holds at fixed
$S$; it makes no uniform approximation over a distribution of unscaled
effects.

## Statements

- [Finite-size correction to the weak-selection rate](finite-size-correction.md)
- [Expected number of successful mutation origins](successful-origins.md)
- [Weak-selection substitution rate](weak-selection-rate.md)
- [Monotonicity and neutral slope of the fixation factor](response-to-selection.md)

## In Mathlib

- [Conditional probability times the probability of the conditioning event](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/ConditionalProbability.lean#L262 "ProbabilityTheory.cond_mul_eq_inter")
- [Strict exponential bound away from zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Exponential.lean#L619 "Real.add_one_lt_exp")
- [Strict increase from a positive derivative](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Deriv/MeanValue.lean#L389 "strictMono_of_deriv_pos")
