# Principal units in a Henselian local ring are squares

Let $A$ be a commutative Henselian local ring with identity and maximal ideal $\mathfrak m$, and suppose $2$ is invertible in $A$. For every $v\in A$ with $v-1\in\mathfrak m$, there exists $r\in A$ with $r-1\in\mathfrak m$ and $r^2=v$.

## Depends on

- [Commutative ring with identity](../commutative-ring-with-identity.md)
- [Local ring](../../../RingTheory/local-rings/local-rings-and-residue-fields/local-ring.md)
- [Henselian local ring](../../../RingTheory/valuation-rings/henselian-local-ring-criteria/henselian-local-ring.md)

## Proof depends on

- [Residue field of a local ring](../../../RingTheory/local-rings/local-rings-and-residue-fields/residue-field-local-ring.md)

## Proof

The polynomial $T^2-v\in A[T]$ reduces to $T^2-1$ over the residue field $A/\mathfrak m$. Its root $1$ is simple because the derivative there is the residue of the unit $2$. The simple-root form of Hensel's lemma gives a root $r$ of $T^2-v$ with residue $1$.

## Sources

- Yong Hu, [*The Pythagoras number and the u-invariant of Laurent series fields in several variables*](https://arxiv.org/pdf/1303.1005v2), *Journal of Algebra* **426** (2015), 243–258. This is the square-root step in a proof of the lifting behind (2.2)(2)(ii), p. 4 of arXiv:1303.1005v2. The proof of Lemma 5.2, pp. 13–14, uses the formal power series case: a unit with constant coefficient $1$ is a square.
