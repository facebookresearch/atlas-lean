# Two branches of Kummer asymptotics on the positive imaginary axis

Fix $a\in i\mathbb R\setminus\{0\}$. Put $z=iR$ for $R>0$, and use principal powers. For $R\to+\infty$ the Kummer function $M(a,1,z)={}_1F_1(a;1;z)$ has the two-branch expansion

$$
\begin{aligned}
M(a,1,z)\sim {}&\frac{e^z z^{a-1}}{\Gamma(a)}
 \sum_{s=0}^{\infty}\frac{(1-a)_s^2}{s!}z^{-s}\\
 &+\frac{e^{i\pi a}z^{-a}}{\Gamma(1-a)}
 \sum_{s=0}^{\infty}\frac{(a)_s^2}{s!}(-z)^{-s}.
\end{aligned}
$$

Here $\Gamma$ is Euler's gamma function and $(u)_s$ denotes the rising factorial. The series are asymptotic, not sums to be evaluated at a finite $R$: each series denotes a Poincaré expansion in its own right. For a fixed integer $N\ge 1$, replace each sum by its terms $0\le s<N$ plus an $O(R^{-N})$ remainder inside its prefactor.

## Depends on

- [Generalized hypergeometric function](generalized-hypergeometric-value.md)
- [Generalized hypergeometric coefficient](generalized-hypergeometric-coefficient.md)
- [Principal value of a complex power](../../elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/principal-value-of-a-complex-power.md)

## Proof depends on

- [The Kummer function on the positive imaginary axis as a sum of two loop integrals](kummer-function-as-a-sum-of-two-loop-integrals.md), one integral for each branch
- [Watson's lemma for loop integrals](../../../asymptotic-analysis/asymptotic-expansions-of-series-and-integrals/watson-lemma-for-loop-integrals.md), for the expansion of each integral with its remainder
- [Binomial series for $(1-z)^{-a}$](../../../sequences-and-series/power-series/binomial-series-for-one-minus-z-to-minus-a.md), for the coefficients
- [Recurrence of the gamma function](../../gamma-function/gamma-function-recurrence.md)
- [The complex gamma function has no zeros away from its poles](../../gamma-function/gamma-function-no-zeros.md), for the two prefactors

## Sources

- F. W. J. Olver et al. (eds.), *NIST Digital Library of Mathematical Functions*, version 1.2.9 (15 December 2026), [§13.7(i), (13.7.2)](https://dlmf.nist.gov/13.7#E2), upper signs at $\arg z=\pi/2$, for both Poincaré series; [§13.2(i), (13.2.4)](https://dlmf.nist.gov/13.2#E4) for the normalization at $b=1$; [§2.1(iii), (2.1.13)–(2.1.14)](https://dlmf.nist.gov/2.1#E13) and the paragraph on multiple expansions after (2.1.16), for the remainder convention.
