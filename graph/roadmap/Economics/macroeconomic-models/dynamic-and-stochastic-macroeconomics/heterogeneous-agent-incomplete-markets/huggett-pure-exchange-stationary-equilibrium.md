# Huggett pure-exchange incomplete-markets stationary equilibrium

In Huggett's pure-exchange heterogeneous-agent economy with CRRA utility ($\sigma > 1$), two-state persistent earnings, and borrowing limit $\underline{a} < 0$, every interest rate $r < 1/\beta - 1$ satisfying $(1 + r)\underline{a} + y_L > \underline{a}$ induces a unique stationary wealth distribution.

Consider a continuum of households solving the [income-fluctuation problem](bewley-huggett-aiyagari-household-problem.md) with unit wage $w = 1$, CRRA utility $u(c) = c^{1-\sigma}/(1-\sigma)$ with $\sigma > 1$, positively persistent two-state Markov earnings $0 < y_L < y_H$ ($\Pi(y_H, y_H) > \Pi(y_L, y_H)$), strict borrowing limit $\underline{a} < 0$, and zero net bond supply. A **Huggett stationary equilibrium** is a pair $(r^*, \mu^*)$ with $r^* > -1$, $(1 + r^*)\underline{a} + y_L > \underline{a}$, and a [stationary distribution](stationary-cross-sectional-wealth-distribution.md) $\mu^* = \mu_{r^*, 1}$ satisfying bond market clearing:

$$
EA(r^*, 1) = \int a\, d\mu^*(a, s) = 0.
$$

**Theorem (Huggett 1993, Theorem 2).**

1. **Unique invariant distribution (follows from Huggett Theorem 2):** For every $r < 1/\beta - 1$ satisfying $(1 + r)\underline{a} + y_L > \underline{a}$, there exists a unique stationary wealth–income distribution $\mu_{r, 1}$ supported on a compact invariant interval $[\underline{a}, \bar{a}(r)] \times S$.

## Depends on

- [Bewley–Huggett–Aiyagari income-fluctuation problem](bewley-huggett-aiyagari-household-problem.md)
- [Stationary cross-sectional wealth distribution and aggregate asset supply](stationary-cross-sectional-wealth-distribution.md)

## Proof depends on


- [Bewley–Huggett–Aiyagari income-fluctuation problem](bewley-huggett-aiyagari-household-problem.md)
- [Stationary cross-sectional wealth distribution and aggregate asset supply](stationary-cross-sectional-wealth-distribution.md)
- [Precautionary saving and unbounded asset accumulation when β(1 + r) ≥ 1](precautionary-saving-and-asset-divergence-at-beta-r-one.md)
- [A marginal-value test for dissaving in Huggett's model](huggett-marginal-value-dissaving.md)
- [The low-income policy reduces assets above the borrowing floor](huggett-low-income-dissaving.md)
- [The high-income savings policy has a fixed point](huggett-high-income-fixed-point.md)
- [The least high-income fixed point bounds a compact invariant state space](huggett-compact-invariant-interval.md)

## Expansion

- **Upper asset bound.** The high-income fixed-point and compact-invariance lemmas justify restricting the kernel to $[\underline a,\bar a(r)]\times S$, where $\bar a(r)$ is the least high-income policy fixed point. They do not state the requested inequality $a'_{r,1}(a,y_H)<a$ for every sufficiently large $a$, nor do they establish confinement from starting points outside this interval.
- **Monotone mixing and uniqueness.** Verify the closed order, stochastic monotonicity of $Q_{r,1}$, and positive crossing probabilities at a common horizon from the least and greatest states. Then apply the monotone-mixing uniqueness criterion (the Stokey–Lucas–Prescott Theorem 12.12 step; Huggett's working paper invokes Hopenhayn–Prescott). The argument requires a positive gross return and income transitions that allow the required paths. The identity transition matrix satisfies the stated strict persistence inequality but leaves both income classes closed, so the uniqueness claim cannot hold under that inequality alone.

## Sources


- Mark Huggett, "The risk-free rate in heterogeneous-agent incomplete-insurance economies", *Journal of Economic Dynamics and Control* 17(5–6):953–969, 1993, [doi:10.1016/0165-1889(93)90024-M](https://doi.org/10.1016/0165-1889(93)90024-M), Section 3, Theorem 2 (pp. 958–960).
- Gary Chamberlain and Charles A. Wilson, "Optimal Intertemporal Consumption under Uncertainty", *Review of Economic Dynamics* 3(3):365–395, 2000, [doi:10.1006/redy.2000.0098](https://doi.org/10.1006/redy.2000.0098), Section 4 (almost-sure divergence of consumption when $\beta R \ge 1$, ruling out a stationary distribution via the precautionary-saving theorem).
- Mark Huggett, "The risk-free rate in heterogeneous-agent incomplete-insurance economies", Journal of Economic Dynamics and Control 17(5–6):953–969 (1993), doi:10.1016/0165-1889(93)90024-M; December 1990 version, Faculty Working Paper No. 90-1712, Appendix, proof of Theorem 3, pp. 13–15 (the stationary-distribution result is numbered Theorem 3 in this version).

