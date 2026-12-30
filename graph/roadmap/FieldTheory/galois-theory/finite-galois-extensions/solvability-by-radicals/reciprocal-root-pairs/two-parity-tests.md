# Square tests for containment in parity subgroups of the reciprocal-pair wreath product

Let $n\ge1$, and let $f\in\mathbb Z[X]$ be a separable reciprocal polynomial of degree $2n$, not necessarily monic. Write $g\in\mathbb Z[U]$ for the unique degree-$n$ polynomial satisfying

$$f(X)=X^n g(X+X^{-1}),\qquad D=g(2)g(-2)=(-1)^n f(1)f(-1).$$

Assume $D\ne0$. The $2n$ roots of $f$ form pairs $\{\alpha_i,\alpha_i^{-1}\}$; the $n$ roots of $g$ are $\beta_i=\alpha_i+\alpha_i^{-1}$. For $h=f,g$ let $G_h$ be the Galois group of the splitting field of $h$ over $\mathbb Q$ in its action on the roots. Assume **$G_g=S_n$** in this action.

Label the pairs and choose one member of each. In the group $S_2\wr S_n=\mathbb F_2^n\rtimes S_n$ preserving the pairs, write an element as $(v,\sigma)$, where $\sigma$ permutes the pairs and the bits of $v$ record which pairs are flipped. Let $s(v)=\sum_i v_i\in\mathbb F_2$ and let $e(\sigma)$ be $0$ for an even permutation and $1$ for an odd one. Define

$$G_1=\{(v,\sigma):s(v)=0\},\qquad G_2=\{(v,\sigma):s(v)=e(\sigma)\}\quad(n\ge2\text{ for }G_2).$$

**Lemma 3.8 (Anderson–Bertelli–O’Dorney).**

- **(a)** $G_f\subseteq G_1$ if and only if $D$ is a square in $\mathbb Q$.
- **(b)** For $n\ge2$, $G_f\subseteq G_2$ if and only if $D\,\operatorname{disc}(g)$ is a square in $\mathbb Q$.

Here $\operatorname{disc}(g)$ is the polynomial discriminant. A positive test gives containment in the indicated subgroup, not equality with it.

## Depends on

- [Reciprocal polynomial](../../../../../Algebra/polynomials/reciprocal-0-1-polynomials/is-reciprocal-poly.md) means $X^{2n}f(1/X)=f(X)$. The nonzero leading and constant coefficients exclude the root zero, and $g(2)g(-2)\ne0$ excludes both $1$ and $-1$, so inversion has no fixed root.
- [Every polynomial over a field has a splitting field](../../../../extensions-and-closure/normal-extensions-and-splitting-fields/splitting-field-existence.md) supplies both fields. The roots $\beta_i$ belong to the splitting field of $f$; [The Galois group acts faithfully on the roots](../../galois-correspondence-and-fixed-fields/faithful-permutation-of-roots.md) identifies $G_f$ with its permutation image (`Polynomial.Gal.galActionHom_injective`). The action of $G_f$ on the pairs is its restriction to the splitting field of $g$.
- The [Permutational wreath product](../../../../../GroupTheory/permutation-groups/finite-permutation-groups/wreath-products-primitive-actions/permutational-wreath-product.md) permutes the $n$ factors of $\mathbb F_2^n$; its [Imprimitive action of a wreath product](../../../../../GroupTheory/permutation-groups/finite-permutation-groups/wreath-products-primitive-actions/imprimitive-wreath-action.md) is the action on the $2n$ roots, with two roots in each block.
- The [Sign of a permutation of a finite set](../../../../../GroupTheory/permutation-groups/symmetric-groups/sign-of-a-permutation/sign-of-a-permutation.md) is $(-1)^{e(\sigma)}$ on the pairs; the [Alternating group on a finite set](../../../../../GroupTheory/permutation-groups/symmetric-groups/alternating-group.md) consists of the permutations of sign $+1$.
- For a degree-$m$ polynomial with leading coefficient $a$ and distinct roots $r_j$, its discriminant is $a^{2m-2}\prod_{i<j}(r_i-r_j)^2$. Its square root $a^{m-1}\prod_{i<j}(r_i-r_j)$ transforms by the sign character, so it is rational exactly when the character is trivial, by [The order-reversing Galois correspondence](../../galois-correspondence-and-fixed-fields/finite-galois-correspondence.md).

## Proof depends on

- Lemma 2.1 groups the root differences into those within and between reciprocal pairs and gives $\operatorname{disc}(f)=D\,\operatorname{disc}(g)^2$ without a monicity assumption (v2, §2, p. 6).
- On the roots of $f$ the sign is $(-1)^{s(v)}$, since permuting whole two-element blocks is even, while on the union of the two separately tagged root sets it is $(-1)^{s(v)+e(\sigma)}$; the corresponding products of root differences therefore test the square classes of $\operatorname{disc}(f)$ and $\operatorname{disc}(f)\operatorname{disc}(g)$, respectively, which by Lemma 2.1 are the classes of $D$ and $D\operatorname{disc}(g)$ (v2, §3, p. 10).
- [Discriminant factorization for reciprocal polynomials](reciprocal-discriminant-factorization.md)
- [Sign of the action on reciprocal roots](sign-on-reciprocal-roots.md)
- [Sign of the action on the tagged root sets](sign-on-tagged-root-sets.md)

## Expansion


The discriminant factorization and the two sign formulas identify the relevant square classes and the alternating-group conditions. Isolate the fixed-field argument that turns each sign condition into a rational square test: use a signed square root of the discriminant for the action on the reciprocal roots, and the product of the two signed square roots for the action on the tagged union.

## Related results

- [Zeros at inverse units under polynomial reversal](https://github.com/facebookresearch/atlas-lean/blob/c7fa5a11d4c34625bbbbfd0a03c5458f5d6c2782/graph/roadmap/Algebra/polynomials/univariate-polynomial-arithmetic/reversal-and-reciprocal-polynomials/reciprocal-zeros.md) relates roots under inversion without making a claim about the Galois group.

## Sources

- Theresa C. Anderson, Adam Bertelli and Evan M. O’Dorney, *Galois groups of reciprocal polynomials and the van der Waerden–Bhargava theorem*, *Algebra Number Theory* **20** (2026), no. 3, 603–628. DOI: `10.2140/ant.2026.20.603`. Locators for [arXiv:2406.18970v2](https://arxiv.org/pdf/2406.18970v2): §2, the passage from $f$ to $g$ and Lemma 2.1, pp. 5–6; §3, the definitions of $G_1,G_2$ in Theorem 3.4, p. 8, and Lemma 3.8(a)–(b) with proof, p. 10.
