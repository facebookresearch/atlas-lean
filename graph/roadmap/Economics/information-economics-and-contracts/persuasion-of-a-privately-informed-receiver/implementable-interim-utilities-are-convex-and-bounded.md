# Implementable interim utilities are the convex functions between the no-disclosure and full-disclosure bounds

In [persuasion of a privately informed receiver](persuasion-mechanisms-for-a-privately-informed-receiver.md), for a function $U : [0, 1] \to \mathbb{R}$ the following are equivalent:

1. $U$ is convex and $\underline U \le U \le \bar U$;
2. $U$ is the interim utility of some incentive-compatible persuasion mechanism;
3. $U$ is the interim utility of some incentive-compatible persuasion mechanism that is equivalent to an experiment.

Correspondingly, for a function $q : [0, 1] \to [0, 1]$ the following are equivalent: (a) $q$ is nonincreasing and $\int_r^1 q(s)\, ds \le \int_r^1 (1 - F(s))\, ds$ for every $r$, with equality at $r = 0$; (b) $q$ is the interim action of some incentive-compatible persuasion mechanism; (c) $q$ is the interim action of some incentive-compatible persuasion mechanism that is equivalent to an experiment.

## Proof sketch

Item 3 implies item 2 by definition. Item 2 implies item 1: by [the characterization of incentive compatibility](incentive-compatible-persuasion-mechanisms.md), $U = \int_r^1 q$ with $q$ nonincreasing, so $U$ is convex; $U \le \bar U$ because $\pi(\omega, r)(\omega - r) \le \max\{\omega - r, 0\}$, and $U \ge \underline U$ because a Receiver who always or never acts gets $\mathbb{E}[\omega] - r$ or $0$. The same arguments, with $U = \int_r^1 q$ and $\bar U(r) = \int_r^1 (1 - F)$, give (c) ⇒ (b) ⇒ (a).

For the step from item 1 to item 3, two facts come first.

*The integrated condition is the convex order.* For distribution functions $H$ and $F$ of probability measures on $[0, 1]$ and $r \in [0, 1]$, Tonelli's theorem with $(x - r)^+ = \int_r^1 \mathbf 1\{s < x\}\, ds$ gives $\int (x - r)^+\, dH(x) = \int_r^1 (1 - H(s))\, ds$, and at $r = 0$ both sides are the mean. So "$\int_r^1 (1 - H) \le \int_r^1 (1 - F)$ for every $r$, with equality at $r = 0$" is equivalent to $H \preceq_C F$ in the sense of [the convex order for finite measures](../../../Probability/correlation-inequalities/convex-order-and-martingale-couplings/convex-order-of-finite-measures.md), which quantifies over convex $\varphi : \mathbb{R} \to \mathbb{R}$; on $[0, 1]$ every such integral is finite. One direction applies the definition to $(x - r)^+$ and to $\pm x$. For the other, a convex $\varphi : \mathbb{R} \to \mathbb{R}$ is continuous on $[0, 1]$, so its piecewise linear interpolants on finer grids, each of the form $a + bx + \sum_k c_k (x - r_k)^+$ with $c_k \ge 0$ on $[0, 1]$, converge to it uniformly on $[0, 1]$, and the inequality for each interpolant passes to the limit.

*Experiments from martingale couplings.* If $H \preceq_C F$, [Strassen's theorem on the line](../../../Probability/correlation-inequalities/convex-order-and-martingale-couplings/strassen-theorem-on-the-line.md) gives a measure $\pi$ on $\mathbb{R}^2$, concentrated on $[0, 1]^2$, with first marginal $H$, second marginal $F$ and $\int \rho(m)(\omega - m)\, d\pi(m, \omega) = 0$ for every bounded measurable $\rho$, that is, $\mathbb{E}_\pi[\omega \mid m] = m$. Let $\mu(\cdot \mid \omega)$ be a [regular conditional distribution](../../../Probability/foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/is-regular-conditional-distribution.md) of $m$ given $\omega$ under $\pi$; it exists because $[0, 1]$ is standard Borel (Mathlib's `ProbabilityTheory.condDistrib`, with `ProbabilityTheory.compProd_map_condDistrib` and `ProbabilityTheory.condDistrib_ae_eq_condExp` at `Mathlib/Probability/Kernel/CondDistrib.lean`, lines 63, 81 and 313 at Mathlib commit fc4f59e5). Then $\mu$ is an experiment whose joint law with the state is $\pi$, so it is direct and its posterior means are distributed according to $H$.

Now let $U$ satisfy item 1. Since $U(0) = \mathbb{E}[\omega]$ and $U(1) = 0$ are forced by the bounds, $U$ is convex and continuous on $[0, 1]$ with right derivative in $[-1, 0]$, so $H(r) = 1 + U'(r^+)$ for $r < 1$ and $H(1) = 1$ is a distribution function on $[0, 1]$ with $\int_r^1 (1 - H) = U(r)$. The bounds give $U \le \bar U$ and $U(0) = \bar U(0)$, with $\bar U(r) = \int_r^1 (1 - F)$, so $H \preceq_C F$. Take the direct experiment $\mu$ above and the mechanism $\pi(\omega, r) = 1 - \mu(r \mid \omega)$, which acts exactly when $m > r$ and is equivalent to the experiment. By $\mathbb{E}[\omega \mid m] = m$, every report and action rule gives type $r$ the payoff $\mathbb{E}[D(m)(m - r)]$ for some measurable $D$ with values in $[0, 1]$, which is at most $\mathbb{E}[(m - r)^+]$, and truth telling with obedience attains it. So the mechanism is incentive compatible, and $U_\pi(r) = \mathbb{E}[(m - r)^+] = \int_r^1 (1 - H) = U(r)$. For (a) ⇒ (c), let $H(r) = 1 - q(r^+)$ for $r < 1$ and $H(1) = 1$; then $\int_r^1 (1 - H) = \int_r^1 q$, so condition (a) gives $H \preceq_C F$, and at each of the countably many jumps of $H$ the mechanism acts on the event $m = r$ with the probability that makes $q_\pi(r) = q(r) \in [1 - H(r), 1 - H(r^-)]$. Type $r$ is indifferent on that event, so the payoff bound and incentive compatibility are unchanged.

## Depends on

- [Persuasion mechanisms for a privately informed receiver](persuasion-mechanisms-for-a-privately-informed-receiver.md)

## Proof depends on

- [Incentive-compatible persuasion mechanisms](incentive-compatible-persuasion-mechanisms.md)
- [Strassen's theorem on the line](../../../Probability/correlation-inequalities/convex-order-and-martingale-couplings/strassen-theorem-on-the-line.md)
- [Convex order and martingale transport plans for finite measures](../../../Probability/correlation-inequalities/convex-order-and-martingale-couplings/convex-order-of-finite-measures.md)
- [Regular conditional distribution (kernel form)](../../../Probability/foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/is-regular-conditional-distribution.md)

## Sources

- A. Kolotilin, T. Mylovanov, A. Zapechelnyuk and M. Li, "Persuasion of a privately informed receiver", *Econometrica* 85(6) (2017), 1949–1964, <https://doi.org/10.3982/ECTA13251>: Section 3, the bounds (8), Theorem 1 and Corollary 1 with condition (10); the step from item 1 to item 3 uses D. Blackwell, "Equivalent comparisons of experiments", *Annals of Mathematical Statistics* 24 (1953), 265–272, as cited in the proof of Theorem 1. Read in the published version.
