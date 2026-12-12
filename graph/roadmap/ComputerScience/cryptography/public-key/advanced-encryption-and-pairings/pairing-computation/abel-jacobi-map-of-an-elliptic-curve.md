# The Abel–Jacobi map of an elliptic curve is a group isomorphism

On an elliptic curve over an algebraically closed field, $P\mapsto(P)-(O)$ is an isomorphism from the group of points to the group of degree-zero divisor classes, so a divisor $\sum_Xn_X(X)$ is principal exactly when it has degree $0$ and $\sum_X[n_X]X=O$.

Let $K$ be an algebraically closed field and $E$ an elliptic curve over $K$, given by a Weierstrass equation, with point at infinity $O$ and the chord-and-tangent group law on $E(K)$. Let $\operatorname{Div}^0(E)$ be the group of divisors of degree $0$ on $E$, let $\operatorname{Prin}(E)\subseteq\operatorname{Div}^0(E)$ be the subgroup of divisors of functions in $K(E)^\times$, and let $\operatorname{Pic}^0(E)=\operatorname{Div}^0(E)/\operatorname{Prin}(E)$.

**Theorem.** The map

$$
E(K)\longrightarrow\operatorname{Pic}^0(E),\qquad P\longmapsto\text{the class of }(P)-(O),
$$

is a group isomorphism. In particular, a divisor $D=\sum_Xn_X(X)$ on $E$ is the divisor of a function in $K(E)^\times$ if and only if $\deg D=0$ and $\sum_X[n_X]X=O$ in $E(K)$.

## Depends on

- [Divisors on a curve](../../../../../AlgebraicGeometry/algebraic-curves/divisors-on-curves/divisors-on-a-curve/curve-divisor.md)
- [Order of an element at a place](../../../../../AlgebraicGeometry/algebraic-curves/divisors-on-curves/place/ord.md)
- [Quotient group](../../../../../GroupTheory/group-basics/quotient-group.md)
- [Group homomorphisms](../../../../../GroupTheory/semigroups-and-monoids/group-homomorphism.md)

## Proof depends on

- [Miller functions](miller-functions.md)

## Expansion

Sutherland's proof: the line functions of [Miller functions](miller-functions.md), with $\operatorname{div}(G_{A,B})=(A)+(B)-(A+B)-(O)$, give $(A)+(B)\sim(A+B)+(O)$, so the map is a homomorphism, and applying this repeatedly shows that every degree-zero divisor $\sum_Xn_X(X)$ is equivalent to $(S)-(O)$ with $S=\sum_X[n_X]X$, so it is surjective. Injectivity comes down to the fact that for $T\neq O$ no function has divisor $(T)-(O)$: Galbraith states this as Theorem 7.9.7 and proves it as Corollary 8.6.5, from his characterization of genus-zero curves (Theorem 8.6.1) and the fact that an elliptic curve does not have genus $0$ (Theorem 8.6.4); Sutherland shows that such a function $t$ would give $K(E)=K(t)$, which is impossible since $E$ has genus $1$. A good expansion adds a page for that fact and for the fact that a principal divisor has degree $0$ (Sutherland, Corollary 23.10). The pages [Abel's criterion, as a hypothesis](../../../../../AlgebraicGeometry/elliptic-curves/genus-one-place-gate-and-the-point-class-equival/abel-theorem.md) and [Genus-one `Pic0` as the group of points, under the two hypotheses](../../../../../AlgebraicGeometry/elliptic-curves/genus-one-place-gate-and-the-point-class-equival/genus-one-pic0-equiv.md) state this isomorphism in terms of places, assuming the criterion.

## Sources

- A. V. Sutherland, *18.783 Elliptic Curves*, Lecture 23 notes, MIT, Fall 2023, <https://math.mit.edu/classes/18.783/2023/LectureNotes23.pdf>, Definitions 23.15 and 23.16, equation (1), Theorem 23.17 with its proof, and Corollary 23.10.
- S. D. Galbraith, *Mathematics of Public Key Cryptography*, Cambridge University Press, 2012, doi:10.1017/CBO9781139012843; numbering from the author's extended and corrected version 2.0 chapters, <https://www.math.auckland.ac.nz/~sgal018/crypto-book/crypto-book.html>, Theorems 7.9.7, 7.9.8 and 7.9.9, stated for an elliptic curve over any field, and Section 8.6 (Theorems 8.6.1 and 8.6.4, Corollary 8.6.5).
