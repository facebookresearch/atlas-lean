# The Dirichlet problem for an elliptic operator by continuity from the Laplacian

Let $U \subset \mathbb R^n$ be a nonempty bounded open set and $0 < \alpha < 1$. Let $C^{0,\alpha}(\overline U)$ be the space of the bounded functions on $U$ that satisfy a Hölder condition with exponent $\alpha$, and $C^{2,\alpha}(\overline U)$ the space of the $u \in C^2(U)$ whose derivatives $D^j u$ of all orders $j \le 2$ are in $C^{0,\alpha}(\overline U)$, with the norms

$$
\|f\|_{0,\alpha} = \sup_U |f| + [f]_{\alpha; U} , \qquad \|u\|_{2,\alpha} = \sum_{j \le 2} \|D^j u\|_{0,\alpha} .
$$

These functions and their derivatives extend continuously to $\overline U$.

Let $L$ be a [uniformly elliptic operator](nondivergence-uniformly-elliptic-operator.md) on $U$ with coefficients in $C^{0,\alpha}(\overline U)$ and $c \ge 0$, and put $L_t = (1 - t)(-\Delta) + t L$ for $0 \le t \le 1$. Suppose that:

1. there is a constant $K$ with $\|u\|_{2,\alpha} \le K \bigl( \sup_U |u| + \|L_t u\|_{0,\alpha} \bigr)$ for all $t \in [0, 1]$ and all $u \in C^{2,\alpha}(\overline U)$ that vanish on $\partial U$;
2. for every $f \in C^{0,\alpha}(\overline U)$ there is a $u \in C^{2,\alpha}(\overline U)$ with $-\Delta u = f$ in $U$ and $u = 0$ on $\partial U$.

Then for every $f \in C^{0,\alpha}(\overline U)$ and every $\varphi \in C^{2,\alpha}(\overline U)$ there is exactly one $u \in C^{2,\alpha}(\overline U)$ with $L u = f$ in $U$ and $u = \varphi$ on $\partial U$, and

$$
\|u\|_{2,\alpha} \le C \bigl( \|f\|_{0,\alpha} + \|\varphi\|_{2,\alpha} \bigr)
$$

with a constant $C$ that does not depend on $f$ and $\varphi$.

## Depends on

- [Nondivergence-form second-order uniformly elliptic operator](nondivergence-uniformly-elliptic-operator.md)

## Proof depends on

- [Method of continuity for bounded linear operators](../../../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/method-of-continuity.md)
- [Weak maximum principle for nondivergence-form uniformly elliptic operators](weak-maximum-principle-for-nondivergence-elliptic.md)

## Expansion

A good expansion gives a page for the bound of $\sup_U |u|$ by $\sup_U |L_t u|$ for functions that vanish on $\partial U$, with a constant that does not depend on $t$, and a page for the completeness of $C^{2,\alpha}(\overline U)$.

## Sources

- D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Springer, 2001, <https://doi.org/10.1007/978-3-642-61798-0>, Chapter 6, Theorem 6.14, p. 107 (not read; unverified), for the solvability of the Dirichlet problem.

The main result is derived here.
