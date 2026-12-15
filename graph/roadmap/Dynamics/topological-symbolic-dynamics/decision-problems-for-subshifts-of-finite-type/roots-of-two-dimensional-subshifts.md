# Roots of two-dimensional subshifts

Let $\mathcal{A}$ and $\mathcal{B}$ be finite alphabets. Give their configuration spaces the [product topology](../../../Topology/topological-spaces/subspace-quotient-and-dependent-product-topologi/product-topology.md) with each alphabet discrete. For $v\in\mathbb{Z}^2$, the shift is $(\sigma^v(x))_u=x_{u-v}$ for $u\in\mathbb{Z}^2$. Let $X\subseteq\mathcal{A}^{\mathbb{Z}^2}$ and $Y\subseteq\mathcal{B}^{\mathbb{Z}^2}$ be subshifts, meaning [closed sets](../../../Topology/topological-spaces/open-and-closed-sets/closed-set.md) invariant under every shift, and let $m,n\geq 1$ be integers.

The subshift $X$ is an $(m,n)$th root of $Y$ if there are a subset $Z\subseteq X$ that is both open and closed relative to $X$ and a [homeomorphism](../../../Topology/topological-spaces/homeomorphism.md) $\varphi\colon Z\to Y$ such that

$$
\sigma^{(m,0)}(Z)=Z,\qquad\sigma^{(0,n)}(Z)=Z,
$$

$$
\varphi(\sigma^{(k_1m,k_2n)}(x))=\sigma^{(k_1,k_2)}(\varphi(x))\quad\text{for all }x\in Z\text{ and }k_1,k_2\in\mathbb{Z},
$$

and

$$
X=\bigsqcup_{\substack{0\leq i<m\\0\leq j<n}}\sigma^{(i,j)}(Z).
$$

Here $\bigsqcup$ denotes a union of pairwise disjoint sets.

## Depends on

- [Product topology](../../../Topology/topological-spaces/subspace-quotient-and-dependent-product-topologi/product-topology.md)
- [Closed set](../../../Topology/topological-spaces/open-and-closed-sets/closed-set.md)
- [Homeomorphism](../../../Topology/topological-spaces/homeomorphism.md)

## Proof depends on

None.

## Sources

S. J. Esnay and M. Sablik, Parametrization by horizontal constraints in the study of algorithmic properties of $\mathbb{Z}^2$-subshifts of finite type, Discrete and Continuous Dynamical Systems 43, no. 5, 2002–2046, 2023, https://doi.org/10.3934/dcds.2023001; read in arXiv:2203.00434v2: Section 1.4, definition of a root.
