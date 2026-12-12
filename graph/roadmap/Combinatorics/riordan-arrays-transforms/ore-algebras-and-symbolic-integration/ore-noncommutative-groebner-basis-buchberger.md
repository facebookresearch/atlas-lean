# Non-commutative Gröbner bases and Buchberger's criterion in Ore algebras

In a solvable multivariable Ore algebra, left reduction terminates, every left ideal has a finite left Gröbner basis, and a finite generating set $G$ is a left Gröbner basis if and only if every left S-polynomial of pairs in $G$ reduces to zero modulo $G$.

Let $\mathbb{A}$ be a multivariable Ore algebra of solvable (PBW) type over a field $K$ of characteristic $0$ equipped with an admissible monomial order $\prec$ (either a rational Ore algebra $K(\mathbf{x})\langle \partial_1, \dots, \partial_s \rangle$ with $K$-automorphisms $\sigma_i$ or a polynomial Ore algebra $K[\mathbf{x}]\langle \partial_1, \dots, \partial_s \rangle$ with $\sigma_i(x_j) = c_{ij} x_j + d_{ij}$, $c_{ij} \in K^\times$, and admissible $\prec$). A finite subset $G \subset I \setminus \{0\}$ of a left ideal $I \subseteq \mathbb{A}$ is a **left Gröbner basis** of $I$ if for every nonzero $f \in I$ there exists $g \in G$ such that $\operatorname{lm}(g)$ divides $\operatorname{lm}(f)$ in the commutative exponent monoid $M$.

For nonzero $g, h \in \mathbb{A}$, let $L = \operatorname{lcm}(\operatorname{lm}(g), \operatorname{lm}(h)) = u \cdot \operatorname{lm}(g) = v \cdot \operatorname{lm}(h)$ in $M$ and define the **left S-polynomial**

$$
S(g, h) = \operatorname{lc}(u g)^{-1}\, u g - \operatorname{lc}(v h)^{-1}\, v h.
$$

Then:

1. **Termination of left reduction and finite existence:** Because $\prec$ is a well-ordering and $\operatorname{lm}(P Q) = \operatorname{lm}(P) \cdot \operatorname{lm}(Q)$, every sequence of left reductions modulo a finite set $G$ terminates in finitely many steps, and by Dickson's lemma on $M$ every left ideal $I \subseteq \mathbb{A}$ possesses a finite left Gröbner basis (so $\mathbb{A}$ is left Noetherian).
2. **Non-commutative Buchberger criterion:** A finite set $G \subset I \setminus \{0\}$ generating the left ideal $I$ is a left Gröbner basis of $I$ if and only if for every pair $g, h \in G$, the left S-polynomial $S(g, h)$ left-reduces to $0$ modulo $G$. Iteratively adjoining nonzero S-polynomial remainders terminates in finitely many steps by Dickson's lemma.

## Remarks

This is the non-commutative counterpart of [Gröbner basis](../../../RingTheory/ideals-and-constructions/gr-bner-bases/is-groebner-basis.md) and [Buchberger's criterion](../../../RingTheory/ideals-and-constructions/gr-bner-bases/is-groebner-basis-of-s-polynomial.md).

## Depends on

- [Admissible monomial orders and left reduction in Ore algebras](ore-monomial-order-and-left-reduction.md)

## Proof depends on

- [Admissible monomial orders and left reduction in Ore algebras](ore-monomial-order-and-left-reduction.md)
- [Dickson's lemma for finite products of well-quasi-orders](../../../ComputerScience/concurrent-systems-and-protocols/petri-nets/decision-procedures/dickson-s-lemma.md)

## Sources

- A. Kandri-Rody and V. Weispfenning, "Non-commutative Gröbner bases in algebras of solvable type," *J. Symbolic Comput.* 9 (1990), 1–26 (Theorems 4.6 and 4.10), <https://doi.org/10.1016/S0747-7171(08)80003-X>.
- F. Chyzak and B. Salvy, "Non-commutative elimination in Ore algebras proves multivariate identities," *J. Symbolic Comput.* 26 (1998), 187–227 (§2.2, Theorem 2.1), <https://doi.org/10.1006/jsco.1998.0207>.
