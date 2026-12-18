# The signed discriminant of a quasi-Hermite polynomial

Use the physicists’ Hermite polynomials over the reals, with $H_0(X)=1$, $H_1(X)=2X$, and

$$H_j(X)=2XH_{j-1}(X)-2(j-1)H_{j-2}(X)\qquad (j\ge2).$$

For $j\ge1$ and a parameter $u$, put $Q_{j,u}(X)=H_j(X)+uH_{j-1}(X)$. In particular, $Q_{j,0}=H_j$.

For a positive integer $n$, set

$$A_n=2^{n(3n-5)/2}\prod_{j=1}^{n-1}j^j.$$

As a polynomial in $c$, the discriminant of $Q_{n,c}$ is even and has degree exactly $2(n-1)$. For $c\ne0$ its value is

$$\operatorname{Disc}_X(Q_{n,c})=A_n(-c)^n Q_{n,c}\!\left(-\frac{c^2+2n}{2c}\right).$$

At $c=0$ one obtains the classical Hermite value:

$$\operatorname{Disc}_X(H_n)=2^{3n(n-1)/2}\prod_{j=1}^n j^j.$$

For a degree-$n$ polynomial $f$ with leading coefficient $a$ and roots $\alpha_1,\ldots,\alpha_n$ counted with multiplicity, the signed convention is

$$\operatorname{Disc}_X(f)=a^{2n-2}\prod_{i<j}(\alpha_i-\alpha_j)^2=\frac{(-1)^{n(n-1)/2}}{a}\operatorname{Res}_X(f,f').$$

## Depends on

- [Hermite polynomials in the oscillator convention](../../../Analysis/hilbert-spaces/orthogonal-systems-and-general-orthogonal-series/cartesian-hermite-eigenbases/physicists-hermite-polynomials.md)
- [Polynomials in one variable over a semiring](../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Resultant identity for pairwise sums](../../polynomials/binomial-convolutions-of-rational-power-series/prod-one-sub-add-eq-resultant.md), for the resultant in the discriminant formula.
- [Every polynomial over a field has a splitting field](../../../FieldTheory/extensions-and-closure/normal-extensions-and-splitting-fields/splitting-field-existence.md), for the roots counted with multiplicity in the signed root-product convention.

## Proof depends on

- [The resultant of two adjacent quasi-Hermite polynomials](resultant.md), for the adjacent Hermite resultant used in (4.21).
- [Univariate polynomial arithmetic](../../polynomials/univariate-polynomial-arithmetic/README.md), for the formal derivative.
- Sawa–Uchida’s Theorem 4.1 (v1, pp. 12–13) uses the resultant of a polynomial with its derivative. The Hermite identities $H_n^{\prime}=2nH_{n-1}$ and $H_{n-1}^{\prime}=2XH_{n-1}-H_n$ give the parameters in (4.19), p. 18.
- For the degree and parity in $c$, Proposition 2.6 (p. 4) uses the absence of multiple roots of the lower polynomial and the alternating parity of consecutive polynomials. The authors invoke Proposition 2.9 (p. 6) for simplicity of the roots; (A.8) on p. 28 gives the parity.

## Expansion

Formalize the value, evenness and degree in Sawa–Uchida’s Theorem 4.10, (4.17), and the zero-parameter specialization in Remark 4.11.

## Related results

- [Signed discriminants of the Fibonacci and Lucas polynomials](https://github.com/facebookresearch/atlas-lean/blob/f32d1ed03c21fb8dad0d4cdec3efd8f8374c5fa6/graph/roadmap/Algebra/orthogonal-polynomials/signed-discriminants-of-fibonacci-and-lucas-polynomials.md)
- [Hermite polynomials and Gaussian derivatives](https://github.com/facebookresearch/atlas-lean/blob/51076c7944ebed2c64a1246dc7581b2dbad09f6f/graph/roadmap/Algebra/orthogonal-polynomials/hermite-polynomials-and-gaussian-derivatives/README.md), for comparison with the probabilists’ normalization.

## Sources

- Masanori Sawa and Yukihiro Uchida, [*Discriminants of classical quasi-orthogonal polynomials with application to Diophantine equations*](https://doi.org/10.2969/jmsj/79877987), *Journal of the Mathematical Society of Japan* 71 (2019), no. 3, 831–860. Read as [arXiv:1802.00605v1](https://arxiv.org/abs/1802.00605v1), titled *Discriminants of classical quasi-orthogonal polynomials, with combinatorial and number-theoretic applications*. Locators are for v1: Theorem 4.10 and (4.17), p. 18, and Remark 4.11, p. 19 (Hilbert’s formula as recalled there); (2.6)–(2.7), p. 3 for the signed discriminant; (A.8)–(A.10), p. 28 for the Hermite normalization.
