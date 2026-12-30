# The count in a monic divisibility class

For fixed $d\ge2$ and integers $1\le s\le H$, the monic coefficient class satisfies

$$\#\mathcal G_d(s,H)=\frac{2^dH^d\varphi(s)}{s^{d+1}}+O\!\left(\frac{H^{d-1}2^{\omega(s)}}{s^{d-1}}\right).$$

Here $\varphi$ is the totient and $\omega(s)$ counts distinct prime factors. All coefficients below the leading one are divisible by $s$; the quotient $a_0/s$ must be coprime to $s$. The leading coefficient contributes no choice. The implied constant depends only on $d$: the estimate holds uniformly in $s$ and $H$ with $1\le s\le H$.

## Depends on

- [Divisibility classes for the coefficient sieve](divisibility-classes.md)
- [Euler's totient function](../../../../NumberTheory/arithmetic-functions/divisor-totient-functions/euler-s-totient-function/euler-totient.md)

## Proof depends on

- [Uniform count of coprime integers in a symmetric interval](uniform-count-of-coprime-integers-in-a-symmetric-interval.md), for the possible quotients $a_0/s$ in $[-\lfloor H/s\rfloor,\lfloor H/s\rfloor]$.
- [Positive multiples up to a bound](positive-multiples-up-to-a-bound.md), for the positive choices of each intermediate coefficient; their negatives and zero are allowed too.
- [Number of functions agreeing with a given one on a set](../../../../Combinatorics/elementary-enumeration/functions-with-prescribed-values/card-filter-univ-eq-on.md), with no prescribed values on the $d-1$ positions from $1$ through $d-1$.
- [Counting a finite Cartesian product](../../../../SetTheory/finite-sets/cardinality-of-finite-sets/counting-a-finite-cartesian-product/counting-a-finite-cartesian-product.md), for the independent choices of the constant coefficient and the intermediate coefficients.
- [Telescoping estimate for differences of powers in a normed ring](../../../../Analysis/operator-algebras/banach-algebras-and-functional-calculus/exponential-limits-and-the-lie-trotter-formula/norm-pow-sub-pow-le.md), for the difference between the $(d-1)$st powers of $2\lfloor H/s\rfloor+1$ and $2H/s$.

## Sources

- R. Heyman and I. E. Shparlinski, [*On the Number of Eisenstein Polynomials of Bounded Height*](https://arxiv.org/pdf/1302.6094v1), Appl. Algebra Engrg. Comm. Comput. 24 (2013), 149–156; locators in arXiv:1302.6094v1, §3, Lemma 3, p. 3; §2 for the degree convention on implied constants. The authors obtain this estimate from a lemma of Dubickas.
