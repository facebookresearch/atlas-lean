# Admissible monomial orders and left reduction in Ore algebras

In a PBW-type multivariable Ore algebra, an admissible monomial order satisfies $\operatorname{lm}(\partial_i x_j) = \operatorname{lm}(x_j \partial_i)$ and defines leading terms and left reduction steps modulo a finite operator set.

Let $\mathbb{A} = K[x_1, \dots, x_r]\langle \partial_1, \dots, \partial_s \rangle$ (or the rational Ore algebra $\mathbb{O} = K(\mathbf{x})\langle \partial_1, \dots, \partial_s \rangle$) be a multivariable Ore algebra in which the commutation relations have **solvable (PBW) form**:

$$
\partial_i x_j = c_{ij}\, x_j \partial_i + p_{ij}(\mathbf{x}, \boldsymbol{\partial}) \qquad (c_{ij} \in K^\times),
$$

with respect to a total well-ordering $\prec$ on the commutative monomial monoid $M = \{\mathbf{x}^{\boldsymbol{\alpha}} \boldsymbol{\partial}^{\boldsymbol{\beta}}\}$ (or $M = \{\boldsymbol{\partial}^{\boldsymbol{\beta}}\}$ over $K(\mathbf{x})$). The order $\prec$ is **admissible** if it is compatible with monomial multiplication ($u \prec v \implies w u \prec w v$) and every monomial occurring in $p_{ij}$ is strictly smaller than $x_j \partial_i$ under $\prec$.

For any nonzero $f \in \mathbb{A}$, its **leading monomial** $\operatorname{lm}(f)$, **leading coefficient** $\operatorname{lc}(f)$, and **leading term** $\operatorname{lt}(f) = \operatorname{lc}(f)\operatorname{lm}(f)$ are determined by the $\prec$-greatest monomial in the normal form of $f$. Given a finite set $G \subset \mathbb{A} \setminus \{0\}$, a **one-step left reduction** $f \to_G f'$ replaces $f$ by $f' = f - c \cdot m \cdot g$ whenever some $g \in G$ satisfies $m \cdot \operatorname{lm}(g) = \operatorname{lm}(f)$ (in $M$) and $c = \operatorname{lc}(f) \operatorname{lc}(m g)^{-1}$ cancels $\operatorname{lt}(f)$. An element $r \in \mathbb{A}$ is a **left normal form** of $f$ modulo $G$ if $f \to_G^* r$ and no term of $r$ has monomial divisible by any $\operatorname{lm}(g)$ ($g \in G$).

## Remarks

This generalizes leading-monomial reduction from commutative polynomial rings (see [Gröbner basis](../../../RingTheory/ideals-and-constructions/gr-bner-bases/is-groebner-basis.md)) to non-commutative solvable Ore algebras.

## Depends on

- [Multivariable Ore algebra of linear operators](multivariable-ore-algebra.md)

## Proof depends on

- [Multivariable Ore algebra of linear operators](multivariable-ore-algebra.md)

## Sources

- A. Kandri-Rody and V. Weispfenning, "Non-commutative Gröbner bases in algebras of solvable type," *J. Symbolic Comput.* 9 (1990), 1–26 (§2–§3), <https://doi.org/10.1016/S0747-7171(08)80003-X>.
- F. Chyzak and B. Salvy, "Non-commutative elimination in Ore algebras proves multivariate identities," *J. Symbolic Comput.* 26 (1998), 187–227 (§2.1), <https://doi.org/10.1006/jsco.1998.0207>.
