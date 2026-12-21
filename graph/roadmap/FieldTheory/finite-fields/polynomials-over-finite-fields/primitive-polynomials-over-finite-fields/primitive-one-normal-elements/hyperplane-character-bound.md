# Character sums on a Frobenius hyperplane with selected factors excluded

Let $q$ be a prime power, $n\ge 2$ an integer, $F=\mathbb F_q\subset E=\mathbb F_{q^n}$ and $\sigma(x)=x^q$.
For $f=\sum_i f_i X^i\in F[X]$ write $f(\sigma)x=\sum_i f_i x^{q^i}$. Set

$$
D=1+X+\cdots+X^{n-1},\qquad V=\{x\in E:D(\sigma)x=0\}.
$$

Let $T$ be any subset of the distinct monic irreducible factors of $D$ in $F[X]$. For $x\in V$ put

$$
w_T(x)=\prod_{P\in T}\frac{\mathbf 1_{(D/P)(\sigma)x\ne 0}}{1-q^{-\deg P}},
$$

where the indicator is $1$ when its condition holds and $0$ otherwise. Each quotient removes one copy of $P$; $w_\varnothing=1$ even at zero.

Then $V$ has dimension $n-1$ over $F$ and $\sum_{x\in V} w_T(x)=q^{n-1}$. For every nontrivial group homomorphism $\chi:E^\times\to\mathbb C^\times$, extended by $\chi(0)=0$, and every additive character $\psi:(V,+)\to\mathbb C^\times$ (including the trivial one),

$$
\left|\sum_{x\in V} w_T(x)\chi(x)\psi(x)\right|\le 2^{|T|}q^{n/2}.
$$

## Depends on

- [Finite fields](../../../finite-field-existence.md)
- [Polynomials in Frobenius and their action on a vector](frobenius-annihilator.md)
- [Unique factorization for polynomials over a field](../../../../../RingTheory/factorization-domains/factorization-in-polynomial-rings/polynomial-ring-over-a-ufd-is-a-ufd.md)
- [Multiplicative characters extended by zero](../../../../../NumberTheory/exponential-sums/multiplicative-characters-extended-by-zero/the-multiplicative-character-structure-on-a-mono.md)
- [Additive characters and Gauss sums](../../../../../NumberTheory/exponential-sums/gauss-sums-of-characters/pairing-additive-and-multiplicative-characters-i.md)

## Proof depends on

- [Frobenius generates the Galois group](../../../structure-of-finite-fields/galois-group-is-generated-by-frobenius.md)
- [Normal basis theorem](../../../../galois-theory/finite-galois-extensions/normal-basis-theorem.md)
- [Frobenius rotates normal basis coordinates](../../../../../Combinatorics/elementary-enumeration/necklaces-over-a-group-with-identity-product/normal-basis-map-bijective-frobenius.md)
- [Polynomial division](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/euclidean-division-over-a-field.md) and [quotient rings](../../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/quotient-ring.md)
- [Chinese remainder theorem](../../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/operations-on-ideals/chinese-remainder-theorem-for-rings.md)

## Expansion

Separate the coordinates of $V$ modulo $D$, the additive characters of the residue fields for $P\in T$, and the Gauss sum estimate for a character extended from $V$ to $E$.

## Related results

- [The squarefree-divisor bound for primitive $k$-normal elements](../../../structure-of-finite-fields/primitive-images-of-normal-elements/squarefree-divisor-bound.md) counts normal inputs to a polynomial in Frobenius, rather than summing on the hyperplane itself.

## Sources

Derived here. The conventions for characters and Gauss sums are those of the ATLAS pages linked above.
