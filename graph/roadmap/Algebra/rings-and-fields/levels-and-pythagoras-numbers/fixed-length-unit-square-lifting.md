# Fixed-length sums of squares lift for units

Let $A$ be a commutative Henselian local ring with identity in which $2$ is invertible. Write $k=A/\mathfrak m$ for its residue field, where $\mathfrak m$ is its maximal ideal, and write $\bar a$ for the image of $a\in A$ in $k$. For every integer $n\ge 1$ and every unit $u$ of $A$, the following are equivalent:

- There exist $x_1,\ldots,x_n\in A$ such that $u=\sum_{i=1}^n x_i^2$.
- There exist $y_1,\ldots,y_n\in k$ such that $\bar u=\sum_{i=1}^n y_i^2$.

## Depends on

- [Commutative ring with identity](../commutative-ring-with-identity.md)
- [Local ring](../../../RingTheory/local-rings/local-rings-and-residue-fields/local-ring.md)
- [Henselian local ring](../../../RingTheory/valuation-rings/henselian-local-ring-criteria/henselian-local-ring.md)
- [Residue field of a local ring](../../../RingTheory/local-rings/local-rings-and-residue-fields/residue-field-local-ring.md)
- [Field](../field.md)
- [Finite sums of squares](../sums-of-squares-and-orderable-fields/sum-of-squares.md)

## Proof depends on

- [Principal units in a Henselian local ring are squares](principal-units-are-squares.md)

## Proof

Reducing a representation in $A$ gives one in $k$. For the converse, lift each $y_i$ to an element $a_i\in A$ and set $b=\sum_{i=1}^n a_i^2$. Then $\bar b=\bar u\ne 0$, so $b$ is a unit. The element $ub^{-1}$ has residue $1$, so there is an $r\in A$ with $r^2=ub^{-1}$. Therefore

$$
u=r^2b=\sum_{i=1}^n (ra_i)^2.
$$

The unit hypothesis is what guarantees that $b$ can be inverted.

## Sources

- Yong Hu, [*The Pythagoras number and the u-invariant of Laurent series fields in several variables*](https://arxiv.org/pdf/1303.1005v2), *Journal of Algebra* **426** (2015), 243–258. See (2.1), p. 3, and (2.2), p. 4 of arXiv:1303.1005v2 for sums of a fixed number of squares. The fixed-length argument above yields the two Henselian conclusions stated in (2.2)(2)(ii), p. 4.
