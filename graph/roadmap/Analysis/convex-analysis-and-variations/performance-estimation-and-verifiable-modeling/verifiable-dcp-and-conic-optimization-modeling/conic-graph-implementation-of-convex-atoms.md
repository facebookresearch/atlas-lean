# Conic graph implementations of convex and concave atoms

A conic graph implementation represents a convex (resp. concave) atom $\phi \colon \mathbb{R}^k \to \mathbb{R} \cup \{\pm\infty\}$ as the optimal value of a small parametric conic optimization problem, equivalently describing its epigraph (resp. hypograph) as the linear projection of a conic-constrained slice.

Let $\mathcal{K} \subseteq \mathbb{R}^m$ be a closed convex cone (typically a Cartesian product of zero, nonnegative orthant, second-order, and positive semidefinite cones). A **conic graph implementation** of a convex atom $\phi \colon \mathbb{R}^k \to \mathbb{R} \cup \{+\infty\}$ consists of linear maps $A \colon \mathbb{R}^k \to \mathbb{R}^m$, $B \colon \mathbb{R}^p \to \mathbb{R}^m$, $b \in \mathbb{R}^m$, and $c \in \mathbb{R}^p$ (with auxiliary variable $y \in \mathbb{R}^p$) such that for every $x \in \mathbb{R}^k$ and $t \in \mathbb{R}$,

$$
\phi(x) \le t \quad \Longleftrightarrow \quad \exists y \in \mathbb{R}^p,\quad c^\top y \le t \;\;\text{and}\;\; A x + B y + b \in \mathcal{K},
$$

or equivalently $\phi(x) = \inf\{c^\top y : A x + B y + b \in \mathcal{K}\}$ whenever the infimum is attained (with the convention $\inf \emptyset = +\infty$ capturing $x \notin \operatorname{dom}\phi$). Symmetrically, a **conic graph implementation** of a concave atom $\psi \colon \mathbb{R}^k \to \mathbb{R} \cup \{-\infty\}$ represents its hypograph $\psi(x) \ge t \iff \exists y \in \mathbb{R}^p,\, c^\top y \ge t$ and $A x + B y + b \in \mathcal{K}$.

For example, the $\ell_1$-norm atom $\|x\|_1$ has an LP graph implementation $\sum_i y_i \le t$, $-y_i \le x_i \le y_i$; the Euclidean norm $\|x\|_2$ has the SOCP graph implementation $(x, t) \in \mathcal{Q}^{k+1}$; and the largest eigenvalue $\lambda_{\max}(X)$ of $X \in \mathbb{S}^d$ has the SDP graph implementation $t I_d - X \in \mathbb{S}^d_+$.

## Depends on

- [Epigraph reformulation equivalence and convexity characterization](epigraph-reformulation-equivalence.md)
- [DCP expression trees, atom specifications, and compliant problems](dcp-expression-tree-and-atom-library.md)

## Proof depends on

- [Epigraph reformulation equivalence and convexity characterization](epigraph-reformulation-equivalence.md)

## Sources

- M. Grant and S. Boyd, "Graph implementations for nonsmooth convex programs," in *Recent Advances in Learning and Control*, Lecture Notes in Control and Information Sciences 371:95–110, Springer, 2008, Section 2–3, [doi:10.1007/978-1-84800-155-8_7](https://doi.org/10.1007/978-1-84800-155-8_7).
- A. Agrawal, R. Verschueren, S. Diamond, and S. Boyd, "A rewriting system for convex optimization problems," *Journal of Control and Decision* 5(1):42–60, 2018, Section 3, [doi:10.1080/23307706.2017.1397554](https://doi.org/10.1080/23307706.2017.1397554).
