# Coprime ideal numerator and denominator of a fraction

For a Dedekind domain $R$ with fraction field $K$ and $0\ne x\in K$, there are nonzero coprime integral ideals $A,B$ with $xB=A$ as fractional ideals.

## Proof sketch

The principal fractional ideal $xR$ is invertible. Its prime-exponent function has finite support. Take $A$ from the positive exponents and $B$ from the negatives with their signs reversed. Then $xR=AB^{-1}$ and therefore $xB=A$. The two supports are disjoint. A maximal ideal containing both products would, by primality, contain a prime factor from each; maximality would identify these two factors, contradicting their disjoint supports. Thus $A+B=R$.

## Depends on

- [Ideal of a ring](../../../commutative-rings/ideal.md)

## Proof depends on

- [Prime factorization isomorphism for fractional ideals](../factorization-mul-equiv.md)
- [A height-one prime of a Dedekind domain is maximal](../../characterizations-of-dedekind-domains/prime-divisors-and-residue-quotients/height-one-prime-is-maximal.md)
- [A proper ideal lies in a maximal ideal](../../../commutative-rings/maximal-ideals-and-quotients/proper-ideal-is-contained-in-a-maximal-ideal.md)
- [A maximal ideal is prime](../../../commutative-rings/maximal-ideals-and-quotients/maximal-ideal-is-prime.md)

## Sources

- ATLAS, checked public graph parent d0ef913973af8ea8db64159cd03e710a07859893 — [checked source](https://github.com/facebookresearch/atlas-lean/blob/d0ef913973af8ea8db64159cd03e710a07859893/MathlibExt/RingTheory/DedekindDomain/FactorizationEquiv.lean#L178), FractionalIdeal.factorizationMulEquiv and its explicit inverse; the positive/negative decomposition is the displayed derived argument.
