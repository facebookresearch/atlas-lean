# On the scalar field, two operator rows with unbounded norms can have no common subsequence of divergence, and in a Banach space of dimension at least two, uncountably many families with unbounded norms can have no common vector of unboundedness

Let $\mathbb K$ be $\mathbb R$ or $\mathbb C$.

**Examples.**

1. On $X=\mathbb K$, for $n\ge1$ let $T_{1,n}x=nx$ when $n$ is even and $T_{1,n}x=0$ when $n$ is odd, and let $T_{2,n}x=nx$ when $n$ is odd and $T_{2,n}x=0$ when $n$ is even. Each row has unbounded operator norms, and every $x\neq0$ has $\limsup_n|T_{m,n}x|=\infty$ for $m=1,2$. But for no $x\in\mathbb K$ is there a sequence of indices $n_1<n_2<\cdots$ with $|T_{1,n_j}x|\to\infty$ and $|T_{2,n_j}x|\to\infty$.
2. Let $X$ be a Banach space over $\mathbb K$ of dimension at least two. For each $y\in X\setminus\{0\}$ choose a nonzero bounded linear functional $\varphi_y$ with $\varphi_y(y)=0$, and let $\mathcal T_y=\{n\varphi_y:n\ge1\}$. Each family $\mathcal T_y$ has unbounded operator norms and common kernel $\ker\varphi_y$, uncountably many of these families are distinct, and no $x\in X$ has $\sup_{n}|n\varphi_y(x)|=\infty$ for every $y\neq0$.

## Depends on

- [Bounded linear operator between normed spaces, and its operator norm](../bounded-linear-operator.md)

## Proof depends on

- [Normalized closed-subspace separator with exact norm](../../../../banach-spaces/duality-and-weak-topologies/hahn-banach-theorem/exists-annihilating-apply-eq-one-norm-eq.md), applied to the closed line spanned by $y$ and a vector $z$ outside it, for $\varphi_y$ with $\varphi_y(y)=0$ and $\varphi_y(z)=1$.
- A one-dimensional subspace of a normed space is closed, and a proper closed subspace has empty interior (plain text).
- [Baire category theorem for completely pseudometrizable spaces](../../../../../Topology/general-topology/baire-category-theorem.md), for ruling out countably many distinct kernels covering $X$.

## Expansion

- Formalize the examples.

## Sources

- Derived here.
