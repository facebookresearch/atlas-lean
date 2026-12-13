# Decentralizing the efficient operating set

In the [production network with entry and its efficient allocation](production-network-with-entry-and-efficient-allocation.md), consider two market structures in which firms sell to the household under monopolistic competition, at price $\frac{\sigma}{\sigma-1}$ times marginal cost, and enter if and only if profit is nonnegative.

- In an *undistorted equilibrium*, firm $j$ sells to firm $k$ facing CES demand with elasticity $\varepsilon_k$, and receives the subsidy $s^x_{jk} = \frac{1}{\varepsilon_k - 1}$ on such sales, so intermediate goods trade at marginal cost.
- In a *distorted equilibrium*, intermediate goods trade at the supplier's marginal cost through take-it-or-leave-it offers, without subsidies.

**Theorem.**

1. For a given operating set $\theta$, both equilibrium allocations are efficient, and their prices equal the planner's multipliers $w$ and $\lambda_j$ up to the numeraire.
2. Every $\theta \in \{0, 1\}^n$ that satisfies the first-order conditions of the [reshaped problem](reshaping-the-planners-problem.md) with $a_j = \frac{1}{\sigma-1}$ and $b_{ij} = \frac{1}{\varepsilon_j - 1} - \frac{1}{\sigma-1}$ is an undistorted equilibrium operating set.
3. Every $\theta \in \{0, 1\}^n$ that satisfies the first-order conditions of the reshaped problem with $a_j = \frac{1}{\sigma-1}$ and $b_{ij} = -\frac{1}{\sigma-1}$ is a distorted equilibrium operating set.

## Depends on

- [Production network with entry and its efficient allocation](production-network-with-entry-and-efficient-allocation.md)
- [Efficient allocation with a fixed operating set](efficient-allocation-with-a-fixed-operating-set.md)
- [Reshaping the planner's problem](reshaping-the-planners-problem.md)

## Proof depends on

- [Efficient allocation with a fixed operating set](efficient-allocation-with-a-fixed-operating-set.md)

## Proof sketch

A proof must:

- for part 1, compare the firms' first-order conditions with the planner's for fixed $\theta$; the subsidy removes the markup on intermediate sales in the undistorted case;
- for parts 2–3, write each firm's profit at the equilibrium prices as the source does in its equations (22)–(25). Then compute the first-order condition of $\mathcal R$ with respect to $\theta_j$ (the source's Lemma 3, equation (12)), and show that with the stated shape parameters it equals the firm's profit condition at a corner.

The source's equation (26) gives the distorted shape parameters through $a^d_j = \frac{1}{\sigma-1}$ and $a^d_j + b^d_{jk} = 0$; this page states them in that form.

## Sources

- M. Taschereau-Dumouchel, "Cascades and fluctuations in an economy with an endogenous production network", *Review of Economic Studies* 93(2):1354–1392, 2026, <https://doi.org/10.1093/restud/rdaf036>: Section 4, Definition 1, Lemma 4, Propositions 4 and 5, equations (17)–(26), with proofs in Appendix A. Pages 1369–1374.
