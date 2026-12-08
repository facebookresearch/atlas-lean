# Efficiencies in stable equilibria

Consider a realization of the techniques $\Phi$ in [random techniques and supply chains](random-techniques-and-supply-chains.md), with $0 < \alpha < 1$, and the equilibrium notions of [countably stable equilibrium](countably-stable-equilibrium.md). Let $\Omega_j$ be the set of supply chains for good $j$.

**Theorem.**

1. In any pairwise stable equilibrium:
    - $j$ sells $c_j = q_j^{\varepsilon}Q^{1-\varepsilon}L$ to the household, and $C = QL$;
    - $q_j = \max_{\varphi \in U_j}z(\varphi)q_{s(\varphi)}^{\alpha}$, or $q_j = 0$ if $U_j$ is empty;
    - $q_j \le \sup_{\omega \in \Omega_j}\prod_{n\ge0}z_n(\omega)^{\alpha^n}$, or $q_j = 0$ if $\Omega_j$ is empty.
2. In any countably stable equilibrium, $q_j = \sup_{\omega \in \Omega_j}\prod_{n\ge0}z_n(\omega)^{\alpha^n}$, or $q_j = 0$ if $\Omega_j$ is empty. Every countably stable equilibrium is efficient.
3. If $H$ is atomless then, with probability one, all countably stable equilibria have the same allocation up to a set of entrepreneurs of measure zero.

## Depends on

- [Countably stable equilibrium](countably-stable-equilibrium.md)

## Proof depends on

- [Efficient labor allocation along a supply chain](efficient-labor-allocation-along-a-supply-chain.md)

## Proof sketch

A proof must:

- derive from pairwise stability that every used technique equates the buyer's shadow value of the input with the supplier's marginal cost,

    $$\lambda_{b(\varphi)} \le z(\varphi)^{-1}\lambda_{s(\varphi)}^{\alpha}w^{1-\alpha}$$

    with equality if $x(\varphi) > 0$. This gives the max formula;

- show that each marginal cost equals the labor used per unit along all chains, which yields $C = QL$ and the household sales, and iterate the max formula with chain feasibility to get the upper bound;
- for countable stability, exhibit a dominating deviation by the countable coalition along a better chain when $q_j$ is below the supremum. The planner's value of a chain from [efficient labor allocation along a supply chain](efficient-labor-allocation-along-a-supply-chain.md) gives the compensation;
- obtain essential uniqueness from the almost sure absence of ties between techniques.

The source notes that a pairwise stable equilibrium in which no one produces always exists, so part 1 does not assert existence.

## Sources

- E. Oberfield, "A theory of input–output architecture", *Econometrica* 86(2):559–589, 2018, <https://doi.org/10.3982/ECTA10731>: Section 2.4, Proposition 1 and equations (5)–(9), with its proof in the Appendix. Pages 568–570.
