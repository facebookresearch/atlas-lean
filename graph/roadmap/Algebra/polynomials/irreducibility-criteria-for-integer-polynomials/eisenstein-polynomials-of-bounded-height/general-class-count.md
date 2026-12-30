# The count in a divisibility class with variable leading coefficient

For fixed $d\ge2$ and integers $1\le s\le H$, the coefficient class with variable nonzero leading coefficient satisfies

$$\#\mathcal H_d(s,H)=\frac{2^{d+1}H^{d+1}\varphi(s)^2}{s^{d+2}}+O\!\left(\frac{H^d}{s^{d-1}}\,2^{\omega(s)}\right).$$

Here $\varphi$ is Euler’s totient and $\omega(s)$ counts distinct prime factors. There are two coprimality conditions: one on $a_0/s$ and one on $a_d$. The implied constant depends only on $d$: the estimate holds uniformly in $s$ and $H$ with $1\le s\le H$.

## Depends on

- [Divisibility classes for the coefficient sieve](divisibility-classes.md)
- [Uniform count of coprime integers in a symmetric interval](uniform-count-of-coprime-integers-in-a-symmetric-interval.md)
- [Euler's totient function](../../../../NumberTheory/arithmetic-functions/divisor-totient-functions/euler-s-totient-function/euler-totient.md)

## Proof depends on

- [Uniform count of coprime integers in a symmetric interval](uniform-count-of-coprime-integers-in-a-symmetric-interval.md)
- [Number of functions agreeing with a given one on a set](../../../../Combinatorics/elementary-enumeration/functions-with-prescribed-values/card-filter-univ-eq-on.md), with no prescribed positions, for independent choices for a fixed set of coefficient positions.

## Expansion

Use divisibility for the intermediate coefficients and the two coprime counts for the end coefficients. In multiplying the estimates the source uses the range from one to the height for the modulus.

## Sources

- R. Heyman and I. E. Shparlinski, [*On the Number of Eisenstein Polynomials of Bounded Height*](https://arxiv.org/pdf/1302.6094v1), Appl. Algebra Engrg. Comm. Comput. 24 (2013), 149–156; locators in arXiv:1302.6094v1, §3, Lemma 5, p. 5, proof pp. 5–6, especially the separate coefficient estimates (4)–(6).
