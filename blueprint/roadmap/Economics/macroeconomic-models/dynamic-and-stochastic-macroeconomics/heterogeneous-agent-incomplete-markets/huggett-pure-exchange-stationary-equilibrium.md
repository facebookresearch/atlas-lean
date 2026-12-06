# Huggett pure-exchange incomplete-markets stationary equilibrium

In Huggett's pure-exchange heterogeneous-agent economy with CRRA utility ($\sigma > 1$), two-state persistent earnings, and borrowing limit $\underline{a} < 0$, every interest rate $r < 1/\beta - 1$ satisfying $(1 + r)\underline{a} + y_L > \underline{a}$ induces a unique stationary wealth distribution, and every stationary equilibrium satisfies $r^* < 1/\beta - 1$.

Consider a continuum of households solving the [income-fluctuation problem](bewley-huggett-aiyagari-household-problem.md) with unit wage $w = 1$, CRRA utility $u(c) = c^{1-\sigma}/(1-\sigma)$ with $\sigma > 1$, positively persistent two-state Markov earnings $0 < y_L < y_H$ ($\Pi(y_H, y_H) > \Pi(y_L, y_H)$), strict borrowing limit $\underline{a} < 0$, and zero net bond supply. A **Huggett stationary equilibrium** is a pair $(r^*, \mu^*)$ with $r^* > -1$, $(1 + r^*)\underline{a} + y_L > \underline{a}$, and a [stationary distribution](stationary-cross-sectional-wealth-distribution.md) $\mu^* = \mu_{r^*, 1}$ satisfying bond market clearing:

$$
EA(r^*, 1) = \int a\, d\mu^*(a, s) = 0.
$$

**Theorem (follows from Huggett 1993, Theorem 2; Chamberlain–Wilson 2000).**

1. **Unique invariant distribution (follows from Huggett Theorem 2):** For every $r < 1/\beta - 1$ satisfying $(1 + r)\underline{a} + y_L > \underline{a}$, there exists a unique stationary wealth–income distribution $\mu_{r, 1}$ supported on a compact invariant interval $[\underline{a}, \bar{a}(r)] \times S$.
2. **Upper bound on equilibrium interest rate:** Every Huggett stationary equilibrium $(r^*, \mu^*)$ satisfies

    $$
    r^* < \frac{1}{\beta} - 1,
    $$

    reflecting precautionary demand for self-insurance against uninsurable earnings risk.

## Depends on

- [Bewley–Huggett–Aiyagari income-fluctuation problem](bewley-huggett-aiyagari-household-problem.md)
- [Stationary cross-sectional wealth distribution and aggregate asset supply](stationary-cross-sectional-wealth-distribution.md)

## Proof depends on

- [Bewley–Huggett–Aiyagari income-fluctuation problem](bewley-huggett-aiyagari-household-problem.md)
- [Stationary cross-sectional wealth distribution and aggregate asset supply](stationary-cross-sectional-wealth-distribution.md)
- [Precautionary saving and unbounded asset accumulation when β(1 + r) ≥ 1](precautionary-saving-and-asset-divergence-at-beta-r-one.md)

## Expansion

Decomposing Huggett's uniqueness theorem and interest-rate bound into self-contained steps requires:

- **Invariant upper asset bound $\bar{a}(r)$:** proving from $\beta(1 + r) < 1$ and CRRA $\sigma > 1$ that the optimal savings policy satisfies $a'_{r, 1}(a, y_H) < a$ for sufficiently large $a$, confining long-run wealth to a compact interval $[\underline{a}, \bar{a}(r)]$.
- **Monotone mixing and unique invariant measure:** proving that $Q_{r, 1}$ satisfies the monotone mixing condition (Stokey–Lucas–Prescott Theorem 12.12) on $[\underline{a}, \bar{a}(r)] \times S$, yielding a unique invariant measure $\mu_{r, 1}$ for every $r < 1/\beta - 1$.
- **Interest-rate bound:** extending [precautionary asset divergence](precautionary-saving-and-asset-divergence-at-beta-r-one.md), which that page states for i.i.d. income, to the persistent two-state earnings here, to rule out any stationary equilibrium with $\beta(1 + r^*) \ge 1$.

## Sources

- Mark Huggett, "The risk-free rate in heterogeneous-agent incomplete-insurance economies", *Journal of Economic Dynamics and Control* 17(5–6):953–969, 1993, [doi:10.1016/0165-1889(93)90024-M](https://doi.org/10.1016/0165-1889(93)90024-M), Section 3, Theorem 2 (pp. 958–960).
- Gary Chamberlain and Charles A. Wilson, "Optimal Intertemporal Consumption under Uncertainty", *Review of Economic Dynamics* 3(3):365–395, 2000, [doi:10.1006/redy.2000.0098](https://doi.org/10.1006/redy.2000.0098), Section 4 (almost-sure divergence of consumption when $\beta R \ge 1$, ruling out a stationary distribution via the precautionary-saving theorem).
