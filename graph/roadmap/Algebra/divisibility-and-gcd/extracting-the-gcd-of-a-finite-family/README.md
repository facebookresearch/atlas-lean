# Extracting the gcd of a finite family

Let $M$ be a commutative monoid with zero and normalized gcds, and assume multiplication by every nonzero element of
$M$ is injective. Let $S$ be a nonempty finite subset of an index set $J$, let $f:J\to M$, and put
$d=\gcd_{i\in S}f(i)$. Then there is a function $g:J\to M$ with $f(i)=d\,g(i)$ for every $i\in S$ and
$\gcd_{i\in S}g(i)=1$. No entry of $f$ needs to be nonzero, and no division operation is assumed.

## Idea

Factoring out the common gcd leaves cofactors with nothing left in common: removing the gcd $6$ from $12$ and $18$
leaves $2$ and $3$. The gcd is recognised by the divisibility test (a common divisor of the
entries is exactly a divisor of their gcd), and it is zero only when every entry is zero. Choosing cofactors is
always possible, but showing that *every* family of cofactors has gcd one needs a nonzero entry; with a division
operation and a nonzero entry, the quotients $f(i)/d$ themselves have gcd one.

## Statements

- [Choosing cofactors with gcd one](choosing-cofactors.md)
- [When every cofactor family has gcd one](arbitrary-cofactors.md): the stronger form when some entry is nonzero.
- [Dividing the entries of a finite family by their gcd](dividing-by-the-gcd.md): the quotient form, when $M$ also
  has a division operation.
- [Common divisors of a finite family](common-divisors.md): the divisibility test that identifies the gcd.
- [When the gcd of a finite family is zero](zero-gcd.md): the gcd is zero exactly when every entry is zero.

## Related results

- [Bézout’s identity for a greatest common divisor](../../../RingTheory/factorization-domains/euclidean-domains/bezout.md)
