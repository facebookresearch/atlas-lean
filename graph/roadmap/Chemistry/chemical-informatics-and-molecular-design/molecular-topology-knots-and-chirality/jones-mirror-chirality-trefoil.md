# Jones Polynomial Mirror Theorem and Chirality of the Trefoil

The Jones polynomial of the mirror image of an oriented link is obtained by substituting $t^{-1}$ for $t$; since the trefoil's Jones polynomial is not invariant under this substitution, the trefoil knot is topologically chiral.

Let $L \subset S^3$ be a tame oriented link and let $L^*$ be its mirror image, the image of $L$ under an orientation-reversing homeomorphism of $S^3$ such as a reflection of $\mathbb{R}^3$, with the induced orientation. The Jones polynomial $V_L(t) \in \mathbb{Z}[t^{1/2}, t^{-1/2}]$ is the isotopy invariant of oriented links determined by $V_{\text{unknot}} = 1$ and the skein relation

$$
t^{-1} V_{L_+}(t) - t\, V_{L_-}(t) = \big(t^{1/2} - t^{-1/2}\big) V_{L_0}(t)
$$

for oriented links $L_+$, $L_-$, $L_0$ whose diagrams agree except near one crossing, which is positive in $L_+$, negative in $L_-$, and oriently smoothed in $L_0$. A knot $K$ is amphicheiral if it is ambient isotopic to its mirror image as an unoriented knot, and chiral otherwise.

**Theorem.** (a) For every oriented link $L$,

$$
V_{L^*}(t) = V_L(t^{-1}).
$$

(b) With this normalization the right-handed (positive) trefoil $3_1$ and its mirror image, the left-handed trefoil, have

$$
V_{3_1}(t) = t + t^{3} - t^{4}, \qquad V_{3_1^*}(t) = t^{-1} + t^{-3} - t^{-4}.
$$

(c) Since $V_{3_1}(t) \ne V_{3_1}(t^{-1})$, the trefoil is chiral.

For part (c) note that the Jones polynomial of a knot does not depend on its orientation, so an isotopy between $3_1$ and $3_1^*$ as unoriented knots would force $V_{3_1}(t) = V_{3_1^*}(t)$.

## Context

Mirror asymmetry of a polynomial invariant gives a rigorous certificate of topological chirality, which cannot be destroyed by any conformational flexibility. Molecular trefoil knots synthesized from metal-templated strands are therefore necessarily chiral as topological objects.

## Depends on

None.

## Proof depends on

None.

## Expansion

Reflecting a diagram exchanges positive and negative crossings while preserving smoothings, so the skein relation for $L^*$ is the skein relation for $L$ with $t$ replaced by $t^{-1}$ after multiplying through by $-1$; since both families satisfy the same normalization, induction on a complexity of diagrams (crossing number and unlinking number) gives part (a). Part (b) is a two-step skein computation: the positive Hopf link has $V = -t^{1/2} - t^{5/2}$ from the relation applied to the two-component unlink with $V = -(t^{1/2} + t^{-1/2})$, and then the trefoil value follows from one more application. Part (c) compares the exponent sets $\{1,3,4\}$ and $\{-1,-3,-4\}$. Prerequisites are existence and well-definedness of the Jones polynomial (for example via the Kauffman bracket and Reidemeister invariance), the value on split unions, independence of orientation for knots, and the uniqueness of a skein-defined invariant given its normalization.

## Sources

- [V. F. R. Jones, A polynomial invariant for knots via von Neumann algebras, Bulletin of the American Mathematical Society 12 (1985) 103-111](https://doi.org/10.1090/S0273-0979-1985-15304-2)
- [L. H. Kauffman, State models and the Jones polynomial, Topology 26 (1987) 395-407](https://doi.org/10.1016/0040-9383%2887%2990009-7)
