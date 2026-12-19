# A simple Shamsuddin derivation has trivial stabilizer

Let $K$ be a field of characteristic zero, let $n\ge1$, and put $R=K[X,Y_1,\ldots,Y_n]$. Choose $a_i,b_i\in K[X]$ for each $1\le i\le n$. The **Shamsuddin derivation** $d$ is the $K$-linear derivation of $R$ determined by

$$
d(X)=1,\qquad d(Y_i)=a_i(X)Y_i+b_i(X)\quad(1\le i\le n).
$$

The coefficients $a_i$ need not be pairwise distinct. An ideal $I$ is *stable under $d$* if $d(f)\in I$ for every $f\in I$. The derivation is *simple* when the only such ideals are $(0)$ and $R$.

The **isotropy group** of $d$ is its stabilizer under conjugation by $K$-algebra automorphisms of $R$: an automorphism $\rho$ belongs to it precisely when $\rho d\rho^{-1}=d$, or equivalently $\rho d=d\rho$.

**Theorem (Bertoncello–Levcovitz, Theorem 3.2).** If $d$ is simple, every $K$-algebra automorphism of $R$ commuting with $d$ is the identity on $R$.

## Remarks

The source's claims beyond the statement above. For two variables ($n=1$), the authors credit Baltazar with the result for simple Shamsuddin derivations, and Mendes and Pan with the extension to arbitrary simple plane derivations, in the form that such a derivation is simple if and only if its isotropy group is trivial (arXiv:1608.04027v1, abstract and pp. 1–2).

## Depends on

- The coefficient [Field](../../../rings-and-fields/field.md) has characteristic zero. The parameters $a_i,b_i$ belong to the single-variable ring described by [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md); the ring $R$ itself is described by [Multivariate polynomials over a commutative semiring](../../multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md), with variables $X,Y_1,\ldots,Y_n$.
- A derivation is a [Linear map](../../../modules/linear-map.md) over $K$ satisfying $d(fg)=d(f)g+f d(g)$, the first-iterate case of [Leibniz rule for iterated derivations](../../../../RingTheory/algebras-and-differentials/iterated-derivations-and-the-leibniz-rule/iterated-leibniz-rule/iterate-mul.md).
- Simplicity is a condition on every [Ideal of a ring](../../../../RingTheory/commutative-rings/ideal.md) in $R$, not just its principal ideals.
- A $K$-algebra automorphism of $R$ is an invertible substitution for the indeterminates fixing every scalar; [Composition of regular functions](../../polynomial-maps-between-affine-spaces/comp.md) gives the coordinate substitution rule. In [Stabilizer of a point under a group action](../../../../GroupTheory/permutation-groups/group-actions/stabilizer-group-action.md), the point is $d$ and the action is $\rho\cdot d=\rho\circ d\circ\rho^{-1}$.

## Proof depends on

- Proposition 3.1 uses commutation with $d$ and simplicity to show that $\rho(X)=X+\alpha$ for a scalar $\alpha\in K$.
- Comparing coefficients in $d(\rho(Y_i))=\rho(d(Y_i))$ in the proof of Theorem 3.2 rules out a nonzero translation and leaves $\rho(Y_i)$ as a constant linear combination of variables with the same coefficient $a_i$, plus a polynomial in $X$.
- Lequain’s results, recalled as Theorems 2.2 and 2.6(a)(iii), apply simplicity to each block of equal coefficients and exclude the polynomial solutions with nonzero forcing in (3.3), leaving $\rho(Y_i)=Y_i$ for every $i$.

## Expansion

Formalize the conjugation stabilizer for the specified polynomial derivation and show that its members fix $X$ and every $Y_i$.

## Sources

- L. N. Bertoncello and D. Levcovitz, *On the isotropy group of a simple derivation*, *Journal of Pure and Applied Algebra* **224** (2020), no. 1, 33–41. DOI: `10.1016/j.jpaa.2019.04.012`; Zbl 1474.13051. Locators for [arXiv:1608.04027v1](https://arxiv.org/pdf/1608.04027v1): definitions, stabilizer and prior two-variable work on pp. 1–2; equal-coefficient blocks and Lequain’s criteria on pp. 3–4; Proposition 3.1 and Theorem 3.2 on p. 4, with its proof continuing through (3.3) on p. 5.
