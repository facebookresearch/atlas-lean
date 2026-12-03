# Surplus transfers in countably stable equilibria

In the setting of [countably stable equilibrium](countably-stable-equilibrium.md), an entrepreneur $j$ is *acyclic* if, ignoring the direction of techniques, its connected component of the graph of $\Phi$ is a tree. Let $\Phi^*$ be the set of techniques whose buyer and supplier are both acyclic.

**Theorem.**

1. In any countably stable equilibrium, $0 \le \tau(\varphi) \le S(\varphi)$ for every $\varphi \in \Phi^*$.
2. For every $\beta \in [0, 1]$ there is a countably stable equilibrium with $\tau(\varphi) = \beta S(\varphi)$ for $\varphi \in \Phi^*$ and $\tau(\varphi) = 0$ otherwise.
3. With probability one, almost every entrepreneur is acyclic.

## Depends on

- [Countably stable equilibrium](countably-stable-equilibrium.md)

## Proof depends on

- [Efficiencies in stable equilibria](efficiencies-in-stable-equilibria.md)

## Proof sketch

A proof must:

- for part 1, express profit as $\Pi_j = \pi_j + \sum_{D_j}\tau - \sum_{U_j}\tau$ in a countably stable equilibrium. A negative $\tau(\varphi)$ makes the supplier drop the contract, with the chain contracting efficiently; a transfer above $S(\varphi)$ makes the buyer switch to its next best technique. Acyclicity makes the "best alternative chain" well defined;
- for part 2, construct the payments and verify that no countable coalition has a dominating deviation;
- for part 3, use the sparseness of the random graph: a continuum of entrepreneurs, each with countably many chains, so two given entrepreneurs' chains overlap with probability zero.

## Sources

- E. Oberfield, "A theory of input–output architecture", *Econometrica* 86(2):559–589, 2018, <https://doi.org/10.3982/ECTA10731>: Section 2.5, the acyclic entrepreneurs, equation (10), the surplus $S(\varphi)$ and Proposition 2, with its proof in the Supplemental Material. Pages 570–572.
