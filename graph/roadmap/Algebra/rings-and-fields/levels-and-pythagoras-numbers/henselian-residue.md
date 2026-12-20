# The level of a Henselian local ring and its residue field

Let $A$ be a commutative Henselian local ring with identity in which $2$ is invertible, and let $k=A/\mathfrak m$ be its residue field, where $\mathfrak m$ is the maximal ideal of $A$. For $R=A$ or $R=k$, let $s(R)$ be the least positive integer $r$ for which $-1$ is a sum of $r$ squares in $R$, with $s(R)=\infty$ if no such integer exists. Let $p(R)$ be the least positive integer $n$ for which every finite sum of squares in $R$ is a sum of $n$ squares, with $p(R)=\infty$ if no such bound exists.

Then $s(A)=s(k)$. Moreover, if $p(k)=n<\infty$, every unit of $A$ that is a finite sum of squares in $A$ is a sum of $n$ squares in $A$. This bound concerns units, not all elements of $A$.

## Depends on

- [Henselian local ring](../../../RingTheory/valuation-rings/henselian-local-ring-criteria/henselian-local-ring.md)
- [Commutative ring with identity](../commutative-ring-with-identity.md)
- [Local ring](../../../RingTheory/local-rings/local-rings-and-residue-fields/local-ring.md)
- [Residue field of a local ring](../../../RingTheory/local-rings/local-rings-and-residue-fields/residue-field-local-ring.md)
- [Field](../field.md)
- [Finite sums of squares](../sums-of-squares-and-orderable-fields/sum-of-squares.md)
- [Level of a field or ring](level.md)
- [Pythagoras number of a field or ring](pythagoras-number.md)

## Proof depends on

- [Level cannot increase along a ring homomorphism](level-under-maps.md)
- [Fixed-length sums of squares lift for units](fixed-length-unit-square-lifting.md)

## Proof

Reduction from $A$ to $k$ gives $s(k)\le s(A)$. If $s(k)=\infty$, this forces $s(A)=\infty$. Otherwise, a representation of $-1$ in $k$ by $s(k)$ squares lifts to a representation of the unit $-1$ in $A$ by the same number of squares. Thus $s(A)\le s(k)$.

Now suppose $p(k)=n<\infty$. If $u$ is a unit of $A$ and a finite sum of squares, its residue is a finite sum of squares in $k$, hence a sum of $n$ squares. Lifting that representation gives a sum of $n$ squares for $u$ in $A$.

## Sources

- Yong Hu, [*The Pythagoras number and the u-invariant of Laurent series fields in several variables*](https://arxiv.org/pdf/1303.1005v2), *Journal of Algebra* **426** (2015), 243–258. In arXiv:1303.1005v2, see (2.1), p. 3, for the field definitions, and (2.2), p. 4, for the ring definitions. Clause (2.2)(2)(ii), p. 4, states the level equality and the inclusion that gives the bound on units.
