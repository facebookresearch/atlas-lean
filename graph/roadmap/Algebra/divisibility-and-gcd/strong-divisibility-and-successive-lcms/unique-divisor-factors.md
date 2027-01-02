# The unique divisor factors of a strong divisibility sequence

Suppose $a_1,a_2,\ldots$ is a strong divisibility sequence of nonzero elements of a commutative gcd-domain $R$. There is exactly one sequence $(b_n)_{n\ge1}$ of nonzero elements of $R$ such that

$$a_n=\prod_{d\mid n}b_d\qquad(n\ge1).$$

The product runs over positive integer divisors, including $n$ itself. These are exact equalities for the given elements $a_n$, not choices of gcd representatives. In particular $b_1=a_1$.

## Depends on

- [Strong divisibility in a gcd-domain](gcd-of-sequence-terms.md)

## Proof depends on

- [Extending a factorization from proper divisors](extending-a-factorization-from-proper-divisors.md): at step $n$ restrict the previously constructed factors to the proper divisors of $n$.
- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../../rings-and-fields/domain.md): two candidate sequences agreeing at every smaller index agree at $n$ by cancellation.

## Expansion

Formalize the exact divisor-factor sequence in Theorem 1.2 as recalled by Nowicki (p. 3).
Compare the exact equality convention with the cited statement. The recursion
uses divisibility in the domain itself, without choosing a fraction-field representative.

## Related results

- [Möbius inversion formula for divisor sums](../../../NumberTheory/arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/m-bius-inversion-for-arithmetic-functions/mobius-inversion.md)

## Sources

- Bliss–Fulan–Lovett–Sommars, as recalled in Andrzej Nowicki, [*Strong divisibility and lcm-sequences*](https://arxiv.org/pdf/1310.2416v1), arXiv:1310.2416v1 (9 October 2013), §1, Theorem 1.2, p. 3; see also the introduction, p. 2. Nowicki states the gcd-domain version of the result. Published in *American Mathematical Monthly* 122 (2015), 958–966, [doi:10.4169/amer.math.monthly.122.10.958](https://doi.org/10.4169/amer.math.monthly.122.10.958).
