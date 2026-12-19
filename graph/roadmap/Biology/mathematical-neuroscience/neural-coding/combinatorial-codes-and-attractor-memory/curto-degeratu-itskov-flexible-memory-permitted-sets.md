# Curto-Degeratu-Itskov permitted sets of symmetric threshold-linear networks are clique complexes

In symmetric threshold-linear networks built from a graph with weak excitation on edges and stronger inhibition on non-edges, the sets of neurons supporting stable fixed points are exactly the cliques of the graph, so every clique complex arises as the set of stored patterns.

Let $\dot x = -x + [W x + b]_+$ on $\mathbb{R}^n_{\ge 0}$ with $W$ symmetric, $W_{ii} = 0$. A set $\sigma \subseteq [n]$ is permitted if for some $b \in \mathbb{R}^n$ the network has a stable fixed point with support exactly $\sigma$ (the empty set is permitted, taking $b \le 0$). For a simple graph $G$ on $[n]$ and parameters $0 < \varepsilon < 1$, $\delta > 0$, let $W_{ij} = -1 + \varepsilon$ if $ij$ is an edge and $W_{ij} = -1 - \delta$ if $i \ne j$ is a non-edge.

**Theorem (Curto, Degeratu and Itskov, 2012).** For symmetric $W$ with zero diagonal, a nonempty set $\sigma$ is permitted if and only if the principal submatrix $(I - W)_\sigma$ is positive definite, so permitted sets form a simplicial complex; for the graph-built $W$ with any $0 < \varepsilon < 1$ and $\delta > 0$,

$$
\{\sigma \subseteq [n] : \sigma \text{ permitted}\} = X(G) ,
$$

the clique complex of $G$. Indeed for a clique $(I - W)_\sigma = (1 - \varepsilon)\mathbf 1 \mathbf 1^\top + \varepsilon I$ is positive definite, while a set containing a non-edge $\{i, j\}$ contains the principal submatrix with off-diagonal entries $1 + \delta$, whose determinant $1 - (1 + \delta)^2$ is negative.

## Depends on

None.

## Proof depends on

- [Cauchy interlacing, upper half](../../../../Analysis/operator-theory/eigenvalue-inequalities/cauchy-interlacing-theorem/eigenvalue-compression-le-eigenvalue.md)
- [Asymptotic stability implies Lyapunov stability](../../../../Dynamics/smooth-dynamics/stability-of-equilibria/is-lyapunov-stable-on-2.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Fixed points supported on sigma, stability of the restricted linearization and the positive-definiteness criterion; choice of b realizing a permitted support.
2. Heredity of positive definiteness to principal submatrices and the simplicial-complex property.
3. Graph-built W: positive definiteness on cliques and the negative 2 x 2 minor on non-edges.

## Sources

- [C. Curto, A. Degeratu and V. Itskov, *Flexible memory networks*, Bull. Math. Biol. 74 (2012), 590-614](https://doi.org/10.1007/s11538-011-9678-9)
