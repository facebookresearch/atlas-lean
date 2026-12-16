# A quaternion is invertible exactly when its norm is nonzero

Let $F$ be a field of characteristic different from two and $a,b\in F^\times$. Let $Q=(a,b)_F$ be the four-dimensional $F$-algebra with basis $1,i,j,k$, central scalars and relations $i^2=a$, $j^2=b$, $k=ij=-ji$. For $q\in Q$, let $N(q)=q\overline q\in F$. Then $q$ has a two-sided multiplicative inverse in $Q$ if and only if $N(q)\ne0$. In that case the inverse is $N(q)^{-1}\overline q$, where $N(q)^{-1}$ is taken in the scalar field.

## Depends on

- [Field](../../rings-and-fields/field.md)
- [Ring with identity](../../rings-and-fields/ring-with-identity.md)
- [Unit: an element with a two-sided inverse](../../../GroupTheory/semigroups-and-monoids/ring-unit.md)
- [Reduced norm](../../not-yet-classified/class-set-hecke/nrd.md)
- [Quaternion conjugation in coordinates](conjugation-in-coordinates.md)

## Proof depends on

- [Multiplicativity of the two-parameter quaternion norm](multiplicativity-of-the-symbol-algebra-norm.md)
- [A quaternion times its conjugate has no imaginary component](product-with-conjugate-is-scalar.md)

## Expansion

- Prove the two-sided identity $\overline q\,q=q\overline q=N(q)$: for $q=x_0+x_1i+x_2j+x_3k$ in $(a,b)_F$, with conjugate $\overline q=x_0-x_1i-x_2j-x_3k$, one has $q\overline q=\overline q\,q=x_0^2-ax_1^2-bx_2^2+abx_3^2\in F$ (stated without proof in Conrad, 2025, §3, equation (3.1) and the sentence after it, p. 7).

## Sources

- Keith Conrad, *Quaternion Algebras*, PDF dated 3 February 2025, <https://kconrad.math.uconn.edu/blurbs/ringtheory/quaternionalg.pdf>, §3, Theorem 3.8 and its proof, p. 7, with the standing characteristic and parameter assumptions from p. 6.
