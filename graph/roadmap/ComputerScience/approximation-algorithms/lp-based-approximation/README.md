# Lp based approximation

- [Integrality gaps of linear programming relaxations](integrality-gaps-of-linear-programming.md)
- [LP rounding for weighted vertex cover](lp-rounding-for-weighted-vertex-cover.md)
- [Primal–dual frequency guarantee for weighted set cover](primal-dual-lp-guarantee.md)
- [Classical approximation guarantees](classical-approximation-guarantees.md)
- [Existence of an optimal fractional cover](exists-is-min-on-fractional-cover.md)
- [Problem](problem.md)
- [State](state.md)
- [Initial](initial.md)
- [Covered](covered.md)
- [Covers](covers.md)
- [Slack](slack.md)
- [Dual Feasible](dual-feasible.md)
- [Admissible](admissible.md)
- [Advance](advance.md)
- [Step](step.md)
- [Run](run.md)
- [Cost](cost.md)
- [Frequency](frequency.md)
- [Dual Value](dual-value.md)
- [Fractional Cover](fractional-cover.md)
- [Relaxation Value](relaxation-value.md)
- [Optimum](optimum.md)
- [Incidence Edges](incidence-edges.md)
- [Covers iff is Vertex Cover](covers-iff-is-vertex-cover.md)
- [Is Fractional Cover min one](is-fractional-cover-min-one.md)
- [Is Optimal Fractional Cover min one](is-optimal-fractional-cover-min-one.md)
- [Threshold Set min one](threshold-set-min-one.md)
- [Frequency pos](frequency-pos.md)
- [Lemma 1.5](covers-threshold-set.md)
- [Theorem 1.6, cost bound](cost-threshold-set-le.md)
- [Theorem 1.6](cost-threshold-set-le-optimum.md)
- [Deterministic rounding, end to end](exists-lp-rounding.md)
- [Frequency Pass](frequency-pass.md)
- [Max Pass](max-pass.md)
- [Threshold Scan](threshold-scan.md)
- [Rounding Step](rounding-step.md)
- [Rounding Step time](rounding-step-time.md)
- [Rounding Step ret](rounding-step-ret.md)
- [Relaxation Program](relaxation-program.md)
- [Covering Constraints](covering-constraints.md)
- [Dual Value le relaxation Value of lagrange](dual-value-le-relaxation-value-of-lagran.md)

In the primal–dual frequency guarantee for weighted set cover, $f$ is the maximum number of indexed sets containing any one element of the nonempty ground set.

## Remarks

The source's claims beyond the statement above.

For vertex cover, viewed as set cover with edges as elements, $f = 2$.

## Background

- [Chvátal's bound](../greedy-set-cover/weighted-greedy-set-cover-approx.md)
- [Weighted vertex cover by the pricing method](../weighted-vertex-cover-by-the-pricing-method/README.md)
- [Goemans–Williamson integrality gap for proper constrained forest problems](../primal-dual-method-for-constrained-forests/exists-forest-cost-le-of-lp-feasible.md)

## Sources

- D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*, Cambridge University Press, 2011, §1.4 (weak duality), §1.5 (Algorithm 1.1, Theorem 1.9) and §7.1 (Algorithm 7.1, Theorem 7.1 and its proof).
- R. Bar-Yehuda and S. Even, "A linear-time approximation algorithm for the weighted vertex cover problem", *Journal of Algorithms* 2 (1981), 198–203, the origin of the algorithm as attributed in the notes to Chapter 1 of Williamson and Shmoys.
