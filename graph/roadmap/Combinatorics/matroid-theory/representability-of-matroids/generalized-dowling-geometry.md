# Generalized Dowling geometry of a group presentation

A *triangle matroid* has rank three and a basis $B=\{b^{(1)},b^{(2)},b^{(3)}\}$ such that every element lies on a line spanned by two members of $B$. Kühne and Yashfe use the three sides to encode a group presentation by a multiplicative von Staudt construction. (not read; unverified)

Let $\langle S\mid R\rangle$ be a finite presentation with relators of length three. Take three vertices and, for each label $a\in\{e\}\cup S\cup S^{-1}$, three distinct formal copies $a^{(i)}$, one for each side $i$. Here $e$ is the identity label and the indices are cyclic modulo three. On this set of points, form the following family $\mathcal L$ of candidate lines:

- For each $i$, take $b^{(i)},b^{(i+1)}$ together with all the points $a^{(i)}$ on that side.
- For each $s\in S$ and each permutation $(i,j,k)$ of $(1,2,3)$, take $\{s^{(i)},(s^{-1})^{(j)},e^{(k)}\}$.
- Take $\{e^{(1)},e^{(2)},e^{(3)}\}$.
- For each relator $xyz\in R$, take $\{x^{(2)},y^{(1)},z^{(3)}\}$, in that side order.

Assume that any two **distinct** members of $\mathcal L$ meet in at most one point. No member contains all three vertices. Under these conditions the list specifies the dependent rank-two flats of a unique rank-three matroid with basis $B$: this is the generalized Dowling geometry $N_{S,R}$ of Definition 4.3. The intersection condition is on the listed sets, not on the lengths of the relators.

## Depends on

- [Matroids](matroids-given-by-rank-functions.md)
- [Finitely presented group](../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/finitely-presented-group.md)

## Proof depends on

None.

## Sources

- L. Kühne and G. Yashfe, “Representability of matroids by $c$-arrangements is undecidable”, *Israel Journal of Mathematics* 252 (2022), 95–147, [doi:10.1007/s11856-022-2345-z](https://doi.org/10.1007/s11856-022-2345-z). In [arXiv:1912.06123v2](https://arxiv.org/abs/1912.06123v2): §2, first paragraph (the multiplicative von Staudt construction); Definition 3.9 and Lemma 3.10 (presentation and length-three relators); Definition 4.1 (triangle matroid); Definition 4.3, displayed family and the sentence immediately following it on p. 8 (intersection condition and uniqueness). (not read; unverified)
