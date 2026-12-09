# Effective closure of partial-finite ideals in rational Ore algebras

A left ideal $I$ in a rational Ore algebra $\mathbb{O} = K(\mathbf{x})\langle \boldsymbol{\partial} \rangle$ is $\partial$-finite when $\dim_{K(\mathbf{x})} \mathbb{O}/I < \infty$; left Gröbner bases make addition, multiplication, and operator action effectively computable on $\partial$-finite functions.

Let $\mathbb{O} = K(x_1, \dots, x_r)\langle \partial_1, \dots, \partial_s \rangle$ be a rational multivariable Ore algebra over a field $K$ of characteristic $0$, acting on a left $\mathbb{O}$-module $\mathcal{F}$. A left ideal $I \subseteq \mathbb{O}$ is **$\partial$-finite** (or **zero-dimensional**) if the quotient $K(\mathbf{x})$-vector space $\mathbb{O} / I$ is finite-dimensional. Equivalently, relative to any admissible term order $\prec$, a left Gröbner basis $G$ of $I$ contains for each $1 \le i \le s$ an operator whose leading monomial is a pure power $\partial_i^{d_i}$, and the set $U(G)$ of monomials not divisible by any $\operatorname{lm}(g)$ ($g \in G$) forms a finite $K(\mathbf{x})$-basis of $\mathbb{O}/I$.

Suppose $f, g \in \mathcal{F}$ are annihilated by $\partial$-finite left ideals $I, J \subseteq \mathbb{O}$ of dimensions $d_1 = \dim_{K(\mathbf{x})} \mathbb{O}/I$ and $d_2 = \dim_{K(\mathbf{x})} \mathbb{O}/J$ with given left Gröbner bases. Then:

1. **Addition:** $f + g$ is annihilated by $I \cap J$, which is $\partial$-finite of dimension at most $d_1 + d_2$, and a left Gröbner basis of $I \cap J$ is computable by linear algebra over $K(\mathbf{x})$ on $U(G_I) \sqcup U(G_J)$.
2. **Product:** When $\mathcal{F}$ is a commutative algebra on which each $(\sigma_i, \delta_i)$ acts with compatible product law $\partial_i(f g) = \sigma_i(f)\partial_i(g) + \delta_i(f) g$ (yielding $\partial_i(f g) = \partial_i(f) g + f \partial_i(g)$ for derivations and $S_n(f g) = S_n(f) S_n(g)$ for shifts), $f \cdot g$ is annihilated by a $\partial$-finite left ideal of dimension at most $d_1 d_2$, effectively computed by reducing $\partial^{\boldsymbol{\alpha}}(f g)$ into $U(G_I) \otimes U(G_J)$.
3. **Operator action:** For any $P \in \mathbb{O}$, $P \cdot f$ is annihilated by the $\partial$-finite left ideal $(I : P) = \{Q \in \mathbb{O} : Q P \in I\}$ of dimension at most $d_1$.

## Remarks

In the univariate differential algebra $K(x)\langle D_x \rangle$, $\partial$-finite modules recover [D-finite formal power series](../holonomic-and-p-recursive-theory/d-finite-formal-power-series.md) and their effective closure on [Effective closure of D-finite series under sum, product, derivative, and integral](../holonomic-and-p-recursive-theory/dfinite-closure-sum-cauchy-derivative.md).

## Depends on

- [Non-commutative Gröbner bases and Buchberger's criterion in Ore algebras](ore-noncommutative-groebner-basis-buchberger.md)

## Proof depends on

- [Non-commutative Gröbner bases and Buchberger's criterion in Ore algebras](ore-noncommutative-groebner-basis-buchberger.md)

## Sources

- F. Chyzak and B. Salvy, "Non-commutative elimination in Ore algebras proves multivariate identities," *J. Symbolic Comput.* 26 (1998), 187–227 (§3, Theorems 3.1–3.4), <https://doi.org/10.1006/jsco.1998.0207>.
- C. Koutschan, "A fast approach to creative telescoping," *Math. Comput. Sci.* 4 (2010), 259–266 (§2), <https://doi.org/10.1007/s11786-010-0055-0>.
