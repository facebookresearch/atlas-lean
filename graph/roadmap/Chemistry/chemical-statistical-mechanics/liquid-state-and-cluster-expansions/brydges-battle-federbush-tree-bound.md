# Battle-Brydges-Federbush Tree-Graph Inequality

For a stable, finite-valued pair potential, the sum over connected graphs of products of Mayer functions is bounded by $e^{\beta Bn}$ times a sum over spanning trees of products of $\beta|\phi|$, which yields convergence of the Mayer expansion for integrable potentials.

Let $d\ge1$, $\beta>0$, and let $\phi:\mathbb{R}^d\to\mathbb{R}$ be even, measurable and finite-valued, and stable with constant $B\ge0$: for all $n\ge2$ and all $x_1,\dots,x_n\in\mathbb{R}^d$,

$$
\sum_{1\le i<j\le n}\phi(x_i-x_j)\ge-Bn .
$$

Write $\phi_{ij}=\phi(x_i-x_j)$ and $f_{ij}=e^{-\beta\phi_{ij}}-1$. Let $\mathcal C_n$ be the connected graphs and $\mathcal T_n$ the spanning trees on $\{1,\dots,n\}$.

**Theorem.** For every $n\ge2$ and every $x_1,\dots,x_n\in\mathbb{R}^d$,

$$
\Bigl|\sum_{G\in\mathcal C_n}\prod_{\{i,j\}\in G}f_{ij}\Bigr|\le e^{\beta Bn}\sum_{T\in\mathcal T_n}\prod_{\{i,j\}\in T}\beta|\phi_{ij}| .
$$

Consequently, if moreover $\|\phi\|_1=\int_{\mathbb{R}^d}|\phi|\,dx<\infty$, the Mayer coefficients $b_n$ (defined with $x_1=0$ and the factor $1/n!$) satisfy $|b_n|\le e^{\beta Bn}\,n^{n-2}(\beta\|\phi\|_1)^{n-1}/n!$, so the activity series of the pressure converges for $|z|<\bigl(e^{\beta B+1}\beta\|\phi\|_1\bigr)^{-1}$.

## Context

The inequality replaced combinatorially intractable sums over connected graphs by sums over trees, and it is the engine behind modern convergence proofs of cluster expansions in statistical mechanics and constructive field theory. It applies to potentials with attractive parts, where sign-based arguments fail.

## Depends on

None.

## Proof depends on

None.

## Expansion

Introduce interpolation parameters on the edges and apply the Brydges-Federbush (Brydges-Kennedy-Abdesselam-Rivasseau) forest formula to $\exp(-\beta\sum_{i<j}s_{ij}\phi_{ij})$, which writes the connected sum as a sum over trees $T$ of $\prod_{e\in T}(-\beta\phi_e)$ times an integral of $\exp(-\beta\sum s_{ij}(t)\phi_{ij})$ against a probability measure on $[0,1]^{n-1}$. Each matrix $s(t)$ is a convex combination of block-diagonal $0$-$1$ matrices associated with set partitions, so stability on each block gives $\sum s_{ij}(t)\phi_{ij}\ge-Bn$ and hence the factor $e^{\beta Bn}$. Integrating over positions with one vertex pinned and using Cayley's formula gives the coefficient bound. Prerequisites include the forest interpolation formula with its positivity and convexity properties, Cayley's formula, and Stirling's estimate.

## Sources

- [D. Brydges and P. Federbush, A new form of the Mayer expansion in classical statistical mechanics, J. Math. Phys. 19 (1978) 2064-2067](https://doi.org/10.1063/1.523586)
- [G. A. Battle and P. Federbush, A phase cell cluster expansion for Euclidean field theories, Ann. Phys. 142 (1982) 95-139](https://doi.org/10.1016/0003-4916%2882%2990230-5)
