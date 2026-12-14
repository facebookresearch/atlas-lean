# Asymptotic expansion of the logarithm of the gamma function in a sector

Let $0<\delta<\pi$. Write $\operatorname{L}\Gamma$ for the logarithm of $\Gamma$ that is holomorphic on the cut plane $\mathbb C\setminus(-\infty,0]$ and real on $(0,\infty)$; it exists and is unique there, since $\Gamma$ has neither zeros nor poles on that simply connected region. As $z\to\infty$ with $|\arg z|\le\pi-\delta$,

$$\operatorname{L}\Gamma(z)\sim\Bigl(z-\tfrac12\Bigr)\operatorname{Log}z-z+\tfrac12\log(2\pi)+\sum_{k\ge1}\frac{B_{2k}}{2k(2k-1)z^{2k-1}},$$

where $B_{2k}$ are the Bernoulli numbers and $\operatorname{Log}$ is the principal logarithm. The expansion is asymptotic in Poincaré's sense: for each $K\ge0$ the difference between the left side and the terms through $k=K$ is $O(|z|^{-2K-1})$, uniformly in the closed sector for fixed $\delta$.

The branch matters. For the principal logarithm of $\Gamma$ the statement is false off the real axis: along $z=iy$ with $y\to\infty$ the imaginary part of $\operatorname{Log}\Gamma(iy)$ stays in $(-\pi,\pi]$, while the imaginary part of the right side grows like $y\log y$.

## Depends on

- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../../../../Analysis/special-functions/elementary-transcendental-functions/principal-logarithm-holomorphic.md)
- [The complex gamma function has no zeros away from its poles](../../../../../Analysis/special-functions/gamma-function/gamma-function-no-zeros.md)

## Proof depends on

- [Euler–Maclaurin formula](../../../../../Analysis/asymptotic-analysis/euler-maclaurin-formula.md)
- [Periodic Bernoulli functions of odd degree are bounded](../../../../../Analysis/asymptotic-analysis/bernoulli-kernel-norm-le.md)

## Expansion

A complete breakdown states three further steps, each on its own page.

- The logarithm of $\Gamma$ through [Euler's limit for the gamma function](../../../../../Analysis/special-functions/gamma-function/gamma-gauss-product-limit.md), with the branch tracked along the limit so that the result is the branch fixed above rather than a principal value.
- Euler–Maclaurin summation applied to the complex-valued $t\mapsto\operatorname{Log}(z+t)$ on $t\ge0$, with the remainder bounded uniformly on the closed sector using $|z+t|\ge\sin(\delta/2)(|z|+t)$.
- The constant $\tfrac12\log(2\pi)$, fixed on the positive real ray, where [the Stirling sequence tends to $\sqrt\pi$](../../../../../Analysis/special-functions/gamma-function/stirling-sequence-limit-sqrt-pi.md).

The first and third of these are already stated as pages credited to Mathlib declarations; the second is not, and no Mathlib declaration states a complex Stirling expansion.

## Sources

- *NIST Digital Library of Mathematical Functions*, Release 1.2.8 of 2026-09-15, equation (5.11.1), stated there for the general logarithm $\operatorname{Ln}\Gamma$ on $|\operatorname{ph}z|\le\pi-\delta$: [§5.11(i)](https://dlmf.nist.gov/5.11).
- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, which states Stirling's formula and records that it is "valid for (large) real $s\in\mathbb R_{>0}$, and more generally for all $s\to\infty$ in $|\arg(s)|<\pi-\delta$ (any $\delta>0$)", naming Euler–Maclaurin summation (Note A.7, p. 726) as one of the usual routes to it: [§B.3, p. 747](https://ac.cs.princeton.edu/home/AC.pdf).
