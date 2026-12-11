# The asymptotic count of monic Eisenstein polynomials

For a fixed integer $d\ge2$, let $E_d(H)$ count monic integer polynomials of degree $d$ and height at most $H$ that are Eisenstein at some prime. As the positive integer $H\to\infty$,

$$E_d(H)=\vartheta_d\,2^dH^d+\begin{cases}O(H^{d-1}),&d>2,\\ O\!\left(H(\log H)^2\right),&d=2,\end{cases}$$

where

$$\vartheta_d=1-\prod_{p\text{ prime}}\left(1-\frac{p-1}{p^{d+1}}\right).$$

The height bounds the $d$ free coefficients, including the constant coefficient. The implied constants may depend on $d$.

## Depends on

- [The two coefficient boxes for counting Eisenstein polynomials](coefficient-boxes.md)
- [Euler products for the two Eisenstein counting constants](euler-factors.md)

## Proof depends on

- [Möbius inclusion–exclusion counts each polynomial once](sieving-over-witnesses.md)
- [The count in a monic divisibility class](monic-class-count.md)
- [Euler products for the two Eisenstein counting constants](euler-factors.md)
- [The sieve error sum at and above degree two](summed-error.md)

## Expansion

Combine the monic class estimate with inclusion–exclusion, extend the absolutely convergent sum using the tail bound (10), and use the appropriate error sum for the fixed degree.

## Sources

- R. Heyman and I. E. Shparlinski, [*On the Number of Eisenstein Polynomials of Bounded Height*](https://arxiv.org/pdf/1302.6094v1), Appl. Algebra Engrg. Comm. Comput. 24 (2013), 149–156; locators in arXiv:1302.6094v1, §1, Theorem 1, p. 2; proof in §4, equations (8)–(12), pp. 6–7; §2, p. 3, for implied constants.
