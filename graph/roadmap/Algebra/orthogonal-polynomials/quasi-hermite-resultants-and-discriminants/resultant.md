# The resultant of two adjacent quasi-Hermite polynomials

Use the physicists’ Hermite polynomials over the reals, with $H_0(X)=1$, $H_1(X)=2X$, and

$$H_j(X)=2XH_{j-1}(X)-2(j-1)H_{j-2}(X)\qquad (j\ge2).$$

For $j\ge1$ and a parameter $u$, put $Q_{j,u}(X)=H_j(X)+uH_{j-1}(X)$. In particular, $Q_{j,0}=H_j$.

Let $n\ge2$ be an integer, let $s,t$ be scalar parameters, and write

$$A_n=2^{n(3n-5)/2}\prod_{j=1}^{n-1}j^j.$$

With $t\ne0$, the resultant in $X$ is

$$\operatorname{Res}_X(Q_{n,s},Q_{n-1,t})=(-1)^{n(n+1)/2} A_n \left(\frac{t}{n-1}\right)^n Q_{n,s}\!\left(-\frac{2(n-1)+st}{2t}\right).$$

If $t=0$, the value does not depend on $s$:

$$\operatorname{Res}_X(Q_{n,s},H_{n-1})=\operatorname{Res}_X(H_n,H_{n-1})=(-1)^{n(n-1)/2}2^n A_n.$$

The convention is $\operatorname{Res}_X(f,g)=a^{\deg g}\prod_{f(\alpha)=0}g(\alpha)$, where $a$ is the leading coefficient of $f$ and its roots are taken with multiplicity.

## Depends on

- [Hermite polynomials in the oscillator convention](../../../Analysis/hilbert-spaces/orthogonal-systems-and-general-orthogonal-series/cartesian-hermite-eigenbases/physicists-hermite-polynomials.md)
- [Polynomials in one variable over a semiring](../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Resultant identity for pairwise sums](../../polynomials/binomial-convolutions-of-rational-power-series/prod-one-sub-add-eq-resultant.md), for the Sylvester-determinant definition of a resultant; here the actual degrees are used.
- [Every polynomial over a field has a splitting field](../../../FieldTheory/extensions-and-closure/normal-extensions-and-splitting-fields/splitting-field-existence.md), for the roots counted with multiplicity in the signed root-product convention.

## Proof depends on

- Sawa–Uchida, v1, §2.1, (2.2)–(2.5) and Lemma 2.1 (p. 3): the root product controls the resultant under multiplication and under division with remainder.
- Their Theorem 3.1, (3.2)–(3.3) (pp. 8–9), applies Schur’s three-term-recurrence formula as recalled in Lemma 2.7 (pp. 4–5). In the Hermite recurrence the multiplier of $H_{j-1}$ is $2X$ and the subtracted multiple of $H_{j-2}$ is $2(j-1)$.
- For the second case, (3.3) removes the $sH_{n-1}$ term; (4.20)–(4.21) (p. 19) give the leading coefficient $2^n$ and the resultant of the unperturbed pair.

## Expansion

Formalize Sawa–Uchida’s Theorem 3.6, equation (3.13), with the separate zero-parameter value from (3.3) and (4.21).

## Related results

- [Hermite polynomials and Gaussian derivatives](https://github.com/facebookresearch/atlas-lean/blob/51076c7944ebed2c64a1246dc7581b2dbad09f6f/graph/roadmap/Algebra/orthogonal-polynomials/hermite-polynomials-and-gaussian-derivatives/README.md), for comparison with the probabilists’ normalization.
- [Pairwise resultants of the Fibonacci and Lucas polynomials](https://github.com/facebookresearch/atlas-lean/blob/4769c955c058993b1c7945231f7156281c225e79/graph/roadmap/Algebra/orthogonal-polynomials/fibonacci-and-lucas-polynomial-resultants.md)

## Sources

- Masanori Sawa and Yukihiro Uchida, [*Discriminants of classical quasi-orthogonal polynomials with application to Diophantine equations*](https://doi.org/10.2969/jmsj/79877987), *Journal of the Mathematical Society of Japan* 71 (2019), no. 3, 831–860. Read as [arXiv:1802.00605v1](https://arxiv.org/abs/1802.00605v1), titled *Discriminants of classical quasi-orthogonal polynomials, with combinatorial and number-theoretic applications*. Locators are for v1: Theorem 3.6 and (3.13), p. 12; (3.3), p. 9 and (4.20)–(4.21), p. 19 for the case $t=0$; (2.1)–(2.2), p. 3, (2.11), p. 5 and (A.8)–(A.9), p. 28 for the conventions.
