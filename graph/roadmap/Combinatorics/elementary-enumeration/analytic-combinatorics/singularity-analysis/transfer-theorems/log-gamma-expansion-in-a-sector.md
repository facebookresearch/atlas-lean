# Asymptotic expansion of the logarithm of the gamma function in a sector

Let $\delta>0$. As $z\to\infty$ with $|\arg z|\le\pi-\delta$, the principal logarithm of $\Gamma$ has the asymptotic expansion

$$\operatorname{Log}\Gamma(z)\sim\Bigl(z-\tfrac12\Bigr)\operatorname{Log}z-z+\tfrac12\log(2\pi)+\sum_{k\ge1}\frac{B_{2k}}{2k(2k-1)z^{2k-1}},$$

where $B_{2k}$ are the Bernoulli numbers and the logarithm is principal on the slit plane. The expansion is asymptotic in Poincaré's sense: for each $K\ge0$ the difference between the left side and the terms through $k=K$ is $O(|z|^{-2K-1})$, uniformly in the closed sector for fixed $\delta$.

## Depends on

- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../../../../Analysis/special-functions/elementary-transcendental-functions/principal-logarithm-holomorphic.md)
- [The complex gamma function has no zeros away from its poles](../../../../../Analysis/special-functions/gamma-function/gamma-function-no-zeros.md)

## Proof depends on

- [Euler–Maclaurin formula](../../../../../Analysis/asymptotic-analysis/euler-maclaurin-formula.md)
- [Periodic Bernoulli functions of odd degree are bounded](../../../../../Analysis/asymptotic-analysis/bernoulli-kernel-norm-le.md)

## Sources

- *NIST Digital Library of Mathematical Functions*, Release 1.2.8 of 2026-09-15, [§5.11(i)](https://dlmf.nist.gov/5.11), equation (5.11.1), stated there for $|\operatorname{ph}z|\le\pi-\delta$.
- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, which states Stirling's formula and records that it is "valid for (large) real $s\in\mathbb R_{>0}$, and more generally for all $s\to\infty$ in $|\arg(s)|<\pi-\delta$ (any $\delta>0$)", naming Euler–Maclaurin summation (Note A.7, p. 726) as one of the usual routes to it: [§B.3, p. 747](https://ac.cs.princeton.edu/home/AC.pdf).
