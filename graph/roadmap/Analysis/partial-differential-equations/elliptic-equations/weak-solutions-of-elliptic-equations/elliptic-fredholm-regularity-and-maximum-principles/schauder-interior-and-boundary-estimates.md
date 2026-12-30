# Schauder C^{2,α} interior and boundary estimates and classical existence

For a uniformly elliptic nondivergence-form operator with $C^{0,\alpha}$ coefficients on a $C^{2,\alpha}$ domain, $C^{2,\alpha}$ solutions satisfy sharp Hölder a priori estimates and the classical Dirichlet problem is uniquely solvable when $c \ge 0$.

Let $0 < \alpha < 1$, let $U \subseteq \mathbb{R}^n$ be a bounded open domain, and let $L$ be uniformly elliptic on $U$ with ellipticity constant $\theta > 0$ and coefficients satisfying $\|a^{ij}\|_{C^{0,\alpha}(\overline{U})}, \|b^i\|_{C^{0,\alpha}(\overline{U})}, \|c\|_{C^{0,\alpha}(\overline{U})} \le \Lambda$.

1. (**Interior Schauder estimate**) For every $V \subset\subset U$ and every bounded solution $u \in C^{2,\alpha}(U) \cap C^0(\overline{U})$ of $Lu = f$ with $f \in C^{0,\alpha}(\overline{U})$,

$$
\|u\|_{C^{2,\alpha}(\overline{V})} \le C(n, \alpha, \theta, \Lambda, \operatorname{dist}(V, \partial U)) \bigl(\|u\|_{C^0(\overline{U})} + \|f\|_{C^{0,\alpha}(\overline{U})}\bigr).
$$

2. (**Global Schauder estimate and existence**) If $\partial U$ is $C^{2,\alpha}$ and $c \ge 0$, then for every $f \in C^{0,\alpha}(\overline{U})$ and $\varphi \in C^{2,\alpha}(\overline{U})$ there exists a unique classical solution $u \in C^{2,\alpha}(\overline{U})$ of $Lu = f$ in $U$, $u = \varphi$ on $\partial U$, satisfying

$$
\|u\|_{C^{2,\alpha}(\overline{U})} \le C(n, \alpha, \theta, \Lambda, U) \bigl(\|\varphi\|_{C^{2,\alpha}(\overline{U})} + \|f\|_{C^{0,\alpha}(\overline{U})}\bigr).
$$

## Depends on

- [Nondivergence-form second-order uniformly elliptic operator](nondivergence-uniformly-elliptic-operator.md)
- [Hölder space $C^{r,\alpha}(\mathbb{R}^n)$](../../../../function-spaces/sobolev-embedding-theorem/mem-holder.md)
- [C^k and C^{k,α} boundary regularity of open sets in ℝⁿ](../../../../function-spaces/sobolev-spaces-and-variational-foundations/ck-and-holder-boundary-regularity-on-rn.md)

## Proof depends on

- [Weak maximum principle for nondivergence-form uniformly elliptic operators](weak-maximum-principle-for-nondivergence-elliptic.md)
- [Hölder space $C^{r,\alpha}(\mathbb{R}^n)$](../../../../function-spaces/sobolev-embedding-theorem/mem-holder.md)
- [Interior Schauder estimate on balls](interior-schauder-estimate-on-balls.md), from which item 1 follows by covering $V$ with balls
- [The Dirichlet problem for an elliptic operator by continuity from the Laplacian](dirichlet-problem-by-continuity-from-the-laplacian.md), which reduces item 2 to the global estimate and the solvability for $-\Delta$ named below

## Expansion

The interior estimate and the passage from the Laplacian to a general operator have pages of their own. What remains is separate pages for: (1) $C^{2,\alpha}$ estimates for the Poisson equation up to the flat part of the boundary of a half-ball; (2) boundary flattening and the global estimate $\|u\|_{C^{2,\alpha}(\overline U)} \le C (\|u\|_{C^0(\overline U)} + \|Lu\|_{C^{0,\alpha}(\overline U)})$ on $C^{2,\alpha}$ domains for functions that vanish on $\partial U$, with $C = C(n, \alpha, \theta, \Lambda, U)$; and (3) the solvability of the Dirichlet problem for $-\Delta$ in $C^{2,\alpha}(\overline U)$ on such domains.

## Sources

- [D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Springer, 2001](https://doi.org/10.1007/978-3-642-61798-0), Chapter 6, Theorems 6.2, 6.6, and 6.14, pp. 90, 98, and 107.
