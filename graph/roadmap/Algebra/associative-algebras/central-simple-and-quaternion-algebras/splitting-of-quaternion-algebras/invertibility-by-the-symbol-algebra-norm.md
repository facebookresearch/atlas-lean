# A quaternion is invertible exactly when its norm is nonzero

Let $F$ be a field of characteristic different from two and $a,b\in F^\times$. Let $Q=(a,b)_F$ be the four-dimensional $F$-algebra with basis $1,i,j,k$, central scalars and relations $i^2=a$, $j^2=b$, $k=ij=-ji$. For $q\in Q$, let $N(q)=q\overline q\in F$. Then $q$ has a two-sided multiplicative inverse in $Q$ if and only if $N(q)\ne0$. In that case the inverse is $N(q)^{-1}\overline q$, where $N(q)^{-1}$ is taken in the scalar field.

## Depends on

- [Field](../../../rings-and-fields/field.md)
- [Ring with identity](../../../rings-and-fields/ring-with-identity.md)
- [Unit: an element with a two-sided inverse](../../../../GroupTheory/semigroups-and-monoids/ring-unit.md)
- [Reduced norm](../orders-in-quaternion-algebras-and-optimal-embedd/class-set-hecke/nrd.md)
- [Quaternion conjugation in coordinates](conjugation-in-coordinates.md)

## Proof depends on

- [Multiplicativity of the two-parameter quaternion norm](multiplicativity-of-the-symbol-algebra-norm.md)
- [A quaternion times its conjugate has no imaginary component](product-with-conjugate-is-scalar.md)

## Expansion

The two-sided inverse argument uses the identity $\overline q\,q=q\overline q=N(q)$ in the two-parameter algebra, with $N(q)$ identified with the coordinate reduced norm. A statement page for this two-sided identity would supply this proof input; scalarity alone is not its full conclusion.

## Sources

- Keith Conrad, *Quaternion Algebras*, PDF dated 3 February 2025, <https://kconrad.math.uconn.edu/blurbs/ringtheory/quaternionalg.pdf>, §3, Theorem 3.8 and its proof, p. 7, with the standing characteristic and parameter assumptions from p. 6.
