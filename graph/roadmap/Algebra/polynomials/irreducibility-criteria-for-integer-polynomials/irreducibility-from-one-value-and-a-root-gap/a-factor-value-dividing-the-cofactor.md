# A small factor value when the product is a prime multiple

Let $g,h\in\mathbb Z[X]$ have positive degree. Suppose that $m$ is an integer, $p$ is a positive prime and $q$ is a nonzero integer such that

$$
(gh)(m)=pq.
$$

Then at least one of $g(m)$ and $h(m)$ divides $q$. For such a value $a$ one has $0<|a|\le |q|$.

## Depends on

- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md)
- [Prime number](../../../../NumberTheory/primes-primality/prime-number.md)
- Divisibility in the integers, with divisors of either sign.

## Proof depends on

- [Euclid's lemma: a prime dividing a product of integers divides one of the factors](../../../../NumberTheory/primes-primality/divisibility-factorization/integer-division-parity-and-units/euclid-lemma.md)
- Evaluation of a product, cancellation of a nonzero integer and the absolute value bound for a divisor of a nonzero integer.

## Sources

- Anca Iuliana Bonciocat and Nicolae Ciprian Bonciocat, [*The Irreducibility of Polynomials That Have One Large Coefficient and Take a Prime Value*](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/75F0D5BFE575274DC80E5FD5A2109424/S0008439500014739a.pdf/irreducibility_of_polynomials_that_have_one_large_coefficient_and_take_a_prime_value.pdf), *Canadian Mathematical Bulletin* **52** (2009), no. 4, 511–520, [doi:10.4153/CMB-2009-052-9](https://doi.org/10.4153/CMB-2009-052-9), [proof of Lemma 1.1](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/75F0D5BFE575274DC80E5FD5A2109424/S0008439500014739a.pdf/irreducibility_of_polynomials_that_have_one_large_coefficient_and_take_a_prime_value.pdf#page=5), p. 515 (PDF page 5), before (1), from the integer factorization through the bound on the first factor value.
- A. I. Bonciocat, N. C. Bonciocat and A. Zaharescu, [*On the irreducibility of polynomials that take a prime power value*](https://ssmr.ro/bulletin/pdf/54-1/Bonciocat.pdf), *Bull. Math. Soc. Sci. Math. Roumanie* **54** (102) (2011), no. 1, 41–54, §2, proof of Lemma 2.1, p. 45 (PDF page 5), before (1), for cancellation and the bound on the other factor value. There the authors use $p^s$ with $s\ge2$ and $p\nmid qf'(m)$ to obtain divisibility by $p^s$ in one factor. Here Euclid's lemma gives divisibility by $p$ in one factor without any derivative condition.
- Mathlib: [Int.natAbs_le_of_dvd_ne_zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Int/Basic.lean#L86 "Int.natAbs_le_of_dvd_ne_zero") for the absolute value bound.
