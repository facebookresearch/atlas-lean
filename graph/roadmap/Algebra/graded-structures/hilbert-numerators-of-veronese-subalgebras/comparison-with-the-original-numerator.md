# Which coefficients of a Veronese numerator dominate the original ones

Let $A$ be a commutative standard graded algebra over a field $k$, of Krull dimension $d$, and write its Hilbert series as $h(t)/(1-t)^d$ with $h(t)=\sum_{j=0}^s h_jt^j$. Suppose $h_j\ge0$ for every $0\le j\le s$. For $r\ge1$, let $h_i^{\langle r\rangle}$ denote the coefficient of $t^i$ in the numerator for $A^{\langle r\rangle}$ with denominator $(1-t)^d$. Read a coefficient beyond the degree of either polynomial as zero.

For every positive integer $r$,

$$h_i^{\langle r\rangle}\ge h_i\qquad(0\le i\le d).$$

If $r\ge d$, then the interior comparisons are strict:

$$h_i^{\langle r\rangle}>h_i\qquad(1\le i\le d-1).$$

The conclusions apply, in particular, when $A$ is Cohen–Macaulay. Both comparisons are with $h_i$ for the original algebra; they do not compare two successive values of $r$.

## Depends on

- [Field](../../rings-and-fields/field.md)
- [Standard Graded Presentation](../../../RingTheory/syzygies-and-resolutions/multigraded-betti-numbers-and-poincar-series/finite-degree-one-presentations-of-graded-algebr/standard-graded-presentation.md)
- [Krull dimension of a commutative semiring](../../../RingTheory/local-rings/krull-dimension/krull-dimension.md)
- [The Hilbert numerator after taking every r-th graded piece](coefficient-formula.md), for the numerator convention and the regraded algebra.
- [Cohen–Macaulay local ring](../../../RingTheory/local-rings/depth-and-regular-sequences/cohen-macaulay-local-ring.md), for the local Cohen–Macaulay condition in the stated special case; the algebra itself is not required to be local.

## Proof depends on

- [The Hilbert numerator after taking every r-th graded piece](coefficient-formula.md), for the bounded-tuple expansion of each coefficient.
- [Weak composition](../../../Combinatorics/integer-partitions/young-diagrams-statistics/compositions-conjugate-partitions-and-dominance/weak-composition.md), for the ordered decompositions counted in the coefficient comparison.

The proof on p. 3 chooses a tuple with $i$ parts equal to $r-1$ and the other $d-i$ parts zero. Thus the weight of the term with index $j=i$ is at least one when that term is present. For $1\le i\le d-1$ and $r\ge d$, the inequality $ir\le d(r-1)$ makes a tuple of sum $ir$ possible as well. Its contribution comes from $h_0=1$ since $A_0=k$. No negative numerator coefficient can cancel it. Nonnegativity in the Cohen–Macaulay case is the result cited immediately before Corollary 1.3.

## Expansion

Formalize Corollary 1.3 and its proof (arXiv:0712.2645v1, p. 3) using separate terms for $j=i$ and $j=0$ in the strict range. Do not impose strictness at either endpoint.

## Related results

- [Hilbert polynomial of a finitely generated graded module](../../../RingTheory/local-rings/graduate-commutative-algebra/filtrations-and-hilbert-functions/hilbert-polynomial-graded-module.md)

## Sources

- Francesco Brenti and Volkmar Welker, [*The Veronese construction for formal power series and graded algebras*](https://doi.org/10.1016/j.aam.2009.01.001), *Advances in Applied Mathematics* **42** (2009). Locators in the authors’ [arXiv:0712.2645v1](https://arxiv.org/pdf/0712.2645v1): §1, Corollary 1.3 and proof, p. 3. W. Bruns and J. Herzog, *Cohen–Macaulay Rings*, Proposition 4.3.1, as recalled there for nonnegativity of the Hilbert numerator coefficients in the Cohen–Macaulay case.
