
# Optimal acceptance follows a reservation signal

In the [marriage market with noisy signals](marriage-market-with-noisy-signals.md), let $\sigma_x$ be a stationary strategy profile of women. Then:

1. there is a unique nonnegative bounded function $v$ on $[\underline\theta, \bar\theta] \times [\underline y, \bar y]$ that satisfies the man's functional equation;
2. if the set of types $x$ for which $\Lambda_x$ has positive Lebesgue measure has positive measure, then for every type $y$ an optimal strategy of the man is the reservation-signal strategy with a threshold $\hat\theta(y) \in [\underline\theta, \bar\theta)$.

## Depends on

- [Marriage market with noisy signals](marriage-market-with-noisy-signals.md)

## Proof depends on

- [Blackwell's sufficient conditions for a contraction](../../../../Analysis/fixed-point-theory/banach-contraction-principle/blackwell-sufficient-conditions.md): a proof prerequisite, for item 1.
- [Banach's fixed-point theorem: existence](../../../../Analysis/fixed-point-theory/banach-contraction-principle/fixed-point-is-fixed-pt.md): a proof prerequisite, for item 1.
- [Banach's fixed-point theorem: uniqueness](../../../../Analysis/fixed-point-theory/banach-contraction-principle/fixed-point-unique.md): a proof prerequisite, for item 1.
- Mathlib (pinned), `MeasureTheory.tendsto_integral_of_dominated_convergence` in `Mathlib/MeasureTheory/Integral/DominatedConvergence.lean`: dominated convergence, for the continuity of $\gamma$ in $\theta$.

The proof is not yet broken down into graph pages; see Expansion.

## Expansion

The proof is not yet broken down into graph pages; it needs:

- the operator

    $$T\xi(\theta, y) = \max\{a\gamma + (1 - a)\beta E[\xi(\cdot, y)],\ \beta E[\xi(\cdot, y)]\},$$

    with $E[\xi(\cdot, y)] = \int \xi(\theta, y)\, m(\theta)\, d\theta$, maps bounded functions to bounded functions and satisfies monotonicity and discounting with constant $\beta$; its unique fixed point is nonnegative (proof obligation);

- the conditional density $h(x \mid \theta, y)$ of the partner's type given $\theta$ and acceptance has the strict monotone likelihood ratio property in $(x, \theta)$, by that of $m$; hence $\gamma(\theta, y) = \int x\, h(x \mid \theta, y)\, dx/(1 - \beta)$ is strictly increasing in $\theta$, because a family with a strictly increasing likelihood ratio is strictly increasing in first-order stochastic dominance (proof obligation);
- $\gamma$ is continuous in $\theta$, and $\gamma(\bar\theta, y) > \beta \Psi(y)$; so either $\gamma(\underline\theta, y) \ge \beta\Psi(y)$ and the threshold is $\underline\theta$, or the equation $\gamma(\hat\theta, y) = \beta \Psi(y)$ has a unique solution in $(\underline\theta, \bar\theta)$, and accepting exactly the signals at or above it is optimal (proof obligation).

## Sources
- H. Chade, "Matching with noise and the acceptance curse", *Journal of Economic Theory* 129(1):81–113, 2006, <https://doi.org/10.1016/j.jet.2005.01.008> (version read: the typeset journal article): Section 3.1, Proposition 1 and its proof (pp. 87–88). The source states the hypothesis of item 2 as nonemptiness of $\Lambda_x$; this page requires positive Lebesgue measure.
