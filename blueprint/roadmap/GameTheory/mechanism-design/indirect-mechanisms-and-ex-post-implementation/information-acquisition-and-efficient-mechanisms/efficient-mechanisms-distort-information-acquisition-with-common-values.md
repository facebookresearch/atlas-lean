# Efficient mechanisms distort information acquisition with common values

In a [monotone environment](monotone-information-acquisition-environments.md), every ex post efficient mechanism:

1. leads (weakly) to underacquisition of information by agent $i$ if $u_{-i}(x, \theta_i, \theta_{-i})$ is supermodular in $(x, \theta_i)$;
2. leads (weakly) to overacquisition of information by agent $i$ if $u_{-i}(x, \theta_i, \theta_{-i})$ is submodular in $(x, \theta_i)$.

The precise form the source proves (Appendix, inequality (31)) is local, with the other agents' experiments fixed: if experiment $\alpha_i'$ is more effective than $\alpha_i$ in Lehmann's order, let $\Delta u$ be the resulting change in expected social surplus and $\Delta v_i$ the change in agent $i$'s expected utility under the mechanism, both gross of the cost of information; then $\Delta u \ge \Delta v_i$ in the supermodular case and $\Delta u \le \Delta v_i$ in the submodular case.

## Proof sketch

Under the monotone environment, utilities stay supermodular in $(x, s_i)$ and the efficient allocation is monotone in $s_i$, so ex post efficient mechanisms are generalized VCG mechanisms whose transfer to agent $i$ is constant in $s_i$ given the allocation. The difference between social utility and agent $i$'s utility then has a global maximum at the efficient allocation and inherits the supermodularity of $u_{-i}$ in $(x, s_i)$, so by Lehmann's theorem its expected value increases in the effectiveness order; this is the inequality $\Delta u \ge \Delta v_i$, reversed in the submodular case.

## Depends on

- [Monotone information acquisition environments](monotone-information-acquisition-environments.md)
- [Information acquisition before an efficient mechanism](information-acquisition-before-an-efficient-mechanism.md)

## Proof depends on

- [VCG mechanisms give efficient information acquisition with private values](vcg-mechanisms-give-efficient-information-acquisition-with-private-values.md)

## Sources

- Dirk Bergemann and Juuso Välimäki, "Information Acquisition and Efficient Mechanism Design", Econometrica 70(3) (2002), 1007–1033, doi:10.1111/1468-0262.00317, Section 6.2, Theorem 2, and the Appendix, proofs of Proposition 5 and Theorem 2 with inequality (31) (pp. 1026–1027, 1030–1032).
