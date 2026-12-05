# Quillen two-variable adjunctions

Let $\mathcal A$, $\mathcal B$ and $\mathcal C$ be model categories complete and cocomplete in a fixed small-diagram universe $w$. A two-variable adjunction consists of bifunctors

$$
F:\mathcal A\times\mathcal B\to\mathcal C,\qquad
G:\mathcal A^{\mathrm{op}}\times\mathcal C\to\mathcal B,\qquad
H:\mathcal B^{\mathrm{op}}\times\mathcal C\to\mathcal A
$$

and bijections of ordinary hom sets, natural in all three variables,

$$
\mathcal C(F(A,B),Z)\cong\mathcal B(B,G(A,Z))\cong\mathcal A(A,H(B,Z)).
$$

It is a Quillen two-variable adjunction if $F$ is a [left Quillen bifunctor](left-quillen-bifunctor.md). Equivalently, $G$ is a right Quillen bifunctor; equivalently, $H$ is. For $i:A\to A'$ and $j:B\to B'$ cofibrations and $p:Z\to Z'$ a fibration, the two right-hand formulations use respectively

$$
G(A',Z)\longrightarrow G(A,Z)\times_{G(A,Z')}G(A',Z'),
\qquad
H(B',Z)\longrightarrow H(B,Z)\times_{H(B,Z')}H(B',Z').
$$

The first map must be a fibration in $\mathcal B$, trivial if $i$ or $p$ is trivial. The second must be a fibration in $\mathcal A$, trivial if $j$ or $p$ is trivial. The limit preservation in each right-hand variable, taken on the displayed domains, follows from the given adjunctions. These are equivalent criteria, not extra independent axioms.

## Depends on

- [Ordinary adjunction](../../../../CategoryTheory/adjunctions-and-kan-extensions/adjunction.md)
- [Ordinary model category](ordinary-model-category.md)
- [Complete and cocomplete category context](complete-and-cocomplete-category-context.md)
- [Left Quillen bifunctors](left-quillen-bifunctor.md)

## Sources

- E. Riehl, [*Categorical Homotopy Theory*](https://emilyriehl.github.io/files/cathtpy.pdf), Cambridge University Press, 2014, (10.1.1), p. 118; Construction 11.1.7 and Lemma 11.1.10, pp. 135–136; Definition 11.4.1, the following discussion of right Quillen bifunctors, and Lemma 11.4.3, p. 143.
