# Stoichiometric four-subspace decomposition and conservation pools

For a metabolic network with stoichiometric matrix $S \in \mathbb{R}^{m \times r}$ of rank $\rho$, the steady-state flux subspace $\ker(S)$ has dimension $r - \rho$ and the left nullspace $\ker(S^\top)$ of linear conserved moiety pools has dimension $m - \rho$, with exact orthogonal complements across concentration and flux spaces.

**Setting.** Consider a deterministic metabolic network of $m \ge 1$ internal metabolites and $r \ge 1$ reactions governed by $\dot{x}(t) = S v(t)$, where $S \in \mathbb{R}^{m \times r}$ is the stoichiometric matrix of rank $\rho = \operatorname{rank}(S) \le \min(m, r)$ and $v(t) \in \mathbb{R}^r$ is the reaction flux vector.

**Theorem (Stoichiometric rank–nullity and conservation pools).**

1. **Dimensions:** $\dim \ker(S) = r - \rho$ (independent steady-state flux pathways) and $\dim \ker(S^\top) = m - \rho$ (independent linear conservation relations).
2. **Orthogonal decompositions:** $\mathbb{R}^r = \ker(S) \oplus \operatorname{im}(S^\top)$ and $\mathbb{R}^m = \operatorname{im}(S) \oplus \ker(S^\top)$ as orthogonal direct sums under the standard Euclidean inner product.
3. **Conserved moieties:** For every $c \in \ker(S^\top)$ (i.e. $S^\top c = 0$) and every differentiable trajectory $x(t)$ solving $\dot{x}(t) = S v(t)$ on $[0, T]$, the linear pool $c^\top x(t)$ is time-invariant: $c^\top x(t) = c^\top x(0)$ for all $t \in [0, T]$, so $x(t) - x(0) \in \operatorname{im}(S)$ for all $t \in [0, T]$.

## Depends on

- [Feasible fluxes of flux balance analysis](../../systems-biology/stochastic-mass-action-metabolic-control-and-flu/fba-feasible.md)

## Proof depends on

None.

## Sources

- B. Ø. Palsson, *Systems Biology: Constraint-based Reconstruction and Analysis*, Cambridge University Press (2015), Part III (stoichiometric matrix subspaces and conservation pools). <https://doi.org/10.1017/cbo9781139854610>
- R. Heinrich and S. Schuster, *The Regulation of Cellular Systems*, Springer (1996), Ch. 2, §§2.2–2.3. <https://doi.org/10.1007/978-1-4613-1161-4>
