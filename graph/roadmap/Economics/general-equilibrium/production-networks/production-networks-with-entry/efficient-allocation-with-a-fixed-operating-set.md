# Efficient allocation with a fixed operating set

In the [production network with entry and its efficient allocation](production-network-with-entry-and-efficient-allocation.md), fix $\theta \in \{0, 1\}^n$ with $\sum_j\theta_jf_j < 1$. Let $\lambda_j$ and $w$ be the multipliers on the goods and labor constraints of the planner's problem with this $\theta$. The *labor productivity* of $j$ is $q_j = w/\lambda_j$, and aggregate productivity is $Q = \bigl(\sum_j\beta_jq_j^{\sigma-1}\bigr)^{1/(\sigma-1)}$.

**Theorem.**

1. The labor productivities of the efficient allocation satisfy

    $$q_j = z_j\theta_jA\Bigl(\sum_i\Omega_{ij}q_i^{\varepsilon_j-1}\Bigr)^{\frac{\alpha_j}{\varepsilon_j-1}} \qquad \text{for all } j.$$

    This system has a unique solution $q$ such that $q_j > 0$ if and only if $j$ operates and has access to an operating cycle. Here an *operating cycle* is a sequence of operating firms $s_1, \dots, s_k$ with $\Omega_{s_is_{i+1}} > 0$ for $i < k$ and $\Omega_{s_ks_1} > 0$, and $j$ *has access* to one if some chain of operating firms with positive $\Omega$ links leads from a member of an operating cycle to $j$.

2. GDP in the efficient allocation is $C = Q\bigl(1 - \sum_j\theta_jf_j\bigr)$.

## Depends on

- [Production network with entry and its efficient allocation](production-network-with-entry-and-efficient-allocation.md)

## Proof depends on

None.

## Proof sketch

A proof must:

- derive the first-order conditions of the convex planner's problem for fixed $\theta$. They give $(1-\alpha_j)\lambda_jy_j = wl_j$ and, through the CES cost function and the normalization constant, the unit-cost recursion for $q$;
- prove existence and uniqueness of the positive solution on the set of firms with access to an operating cycle, by monotone iteration. The map is increasing and, since $\alpha_j < 1$, a contraction on logarithms of the positive coordinates. Firms without such access must have $q_j = 0$;
- for part 2, aggregate with constant returns: final output is $Q$ times the labor left after fixed costs.

## Sources

- M. Taschereau-Dumouchel, "Cascades and fluctuations in an economy with an endogenous production network", *Review of Economic Studies* 93(2):1354–1392, 2026, <https://doi.org/10.1093/restud/rdaf036>: Section 3.1, Lemmas 1 and 2 and footnote 7, with proofs in Appendix A. Pages 1360–1361.
