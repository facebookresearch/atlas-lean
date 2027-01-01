# The asymptotic count of monic Eisenstein polynomials

For a fixed integer $d\ge2$, let $E_d(H)$ count monic integer polynomials of degree $d$ and height at most $H$ that are Eisenstein at some prime. As the positive integer $H\to\infty$,

$$E_d(H)=\vartheta_d\,2^dH^d+\begin{cases}O(H^{d-1}),&d>2,\\ O\!\left(H(\log H)^2\right),&d=2,\end{cases}$$

where

$$\vartheta_d=1-\prod_{p\text{ prime}}\left(1-\frac{p-1}{p^{d+1}}\right).$$

The height bounds the $d$ free coefficients, including the constant coefficient. The implied constants may depend on $d$.

## Depends on

- [The two coefficient boxes for counting Eisenstein polynomials](coefficient-boxes.md)
- [Convergence of finite partial products](../../../../Topology/infinite-sums/infinite-products-along-a-summation-filter/convergence-of-finite-partial-products.md), for the product over the primes
- [Eventual domination by one constant](../../../../Analysis/asymptotic-analysis/big-o-along-a-filter/eventual-domination-by-one-constant.md), for the error terms as $H\to\infty$
- [Real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md), for the error term in degree two

## Proof depends on

- [Möbius inclusion–exclusion counts each polynomial once](sieving-over-witnesses.md)
- [The count in a monic divisibility class](monic-class-count.md)
- [Euler products for the two Eisenstein counting constants](euler-factors.md)
- [Möbius function](../../../../NumberTheory/arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/m-bius-inversion-for-arithmetic-functions/mobius-function.md), at most one in absolute value
- [Euler's totient function](../../../../NumberTheory/arithmetic-functions/divisor-totient-functions/euler-s-totient-function/euler-totient.md), at most its argument
- [Tail bound for sums of inverse powers](../../../../Analysis/sequences-and-series/convergence/tsum-inv-pow-succ-lt.md), for the moduli above the height
- [The sieve error sum at and above degree two](summed-error.md)

## Sources

- R. Heyman and I. E. Shparlinski, [*On the Number of Eisenstein Polynomials of Bounded Height*](https://arxiv.org/pdf/1302.6094v1), Appl. Algebra Engrg. Comm. Comput. 24 (2013), 149–156; locators in arXiv:1302.6094v1, §1, Theorem 1, p. 2; proof in §4, equations (8)–(12), pp. 6–7; §2, p. 3, for implied constants.
