# When the reshaped problem is easy

In the setting of [reshaping the planner's problem](reshaping-the-planners-problem.md), take the shape parameters $a_j = \frac{1}{\sigma-1}$ and $b_{ij} = \frac{1}{\varepsilon_j - 1} - \frac{1}{\sigma-1}$.

**Theorem.**

1. If $\varepsilon_j = \varepsilon$ and $\alpha_j = \alpha$ for all $j$, and $\Omega_{ij} = d_ie_j$ for some vectors $d, e$, then the Karush–Kuhn–Tucker conditions are necessary and sufficient for a solution of $\mathcal R$.
2. Let $\sigma = \varepsilon_j$ for all $j$, and let $\bar\Omega = \omega(\mathbf 1\mathbf 1^{\top} - I)$ with $\omega > 0$, and $\bar\beta$ a constant vector. There is $\nu > 0$ such that, for every $(\Omega, \beta)$ with $\|(\Omega, \beta) - (\bar\Omega, \bar\beta)\| < \nu$, there is $\bar f > 0$ such that, if $f_j < \bar f$ for all $j$, the Karush–Kuhn–Tucker conditions are necessary and sufficient for a solution of $\mathcal R$.

## Depends on

- [Reshaping the planner's problem](reshaping-the-planners-problem.md)

## Proof depends on

- [Efficient allocation with a fixed operating set](efficient-allocation-with-a-fixed-operating-set.md)

## Proof sketch

A proof must:

- for part 1, solve the reshaped recursion in closed form under the rank-one $\Omega$, and verify that the objective is strictly concave in $\theta$ with these shape parameters;
- for part 2, verify strict concavity at $(\bar\Omega, \bar\beta)$ with small fixed costs, and extend it to a neighborhood by continuity of the Hessian.

In both cases, the constraint set $[0, 1]^n$ is convex, so the Karush–Kuhn–Tucker conditions are then sufficient. Their necessity follows from the linear constraints.

## Sources

- M. Taschereau-Dumouchel, "Cascades and fluctuations in an economy with an endogenous production network", *Review of Economic Studies* 93(2):1354–1392, 2026, <https://doi.org/10.1093/restud/rdaf036>: Section 3.2.3, Propositions 2 and 3 and footnote 14; Section 3.2.2, Lemma 3 and the shape parameters (*). Pages 1363–1366.
