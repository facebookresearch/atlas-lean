# Resonance determines the logarithm coefficient

Let $u_1$ and $u_2$ have unit leading coefficients at the exponents $n$ and $-n$, respectively, for positive integer Bessel order $n$. Before the resonant index the recurrence for the second solution reads

$$4k(n-k)b_{2k}=b_{2k-2},\qquad 0<k<n,\qquad b_0=1.$$

At index $2n$ the equation is $b_{2n-2}=-2cn$. Thus the multiplier of $\operatorname{Log}(z)u_1(z)$ is forced to be

$$c=-\frac{2}{4^n n!(n-1)!}.$$

In particular no companion with this nonzero leading coefficient can omit the logarithm.

## Depends on

- [Normalization of the logarithmic Bessel companion](normalization-of-the-logarithmic-bessel-companion.md)

## Proof depends on

- [Recurrence for the logarithmic companion](recurrence-for-the-logarithmic-companion.md)
- [Closed form of a scalar recursion with time-varying multipliers](../../../ordinary-differential-equations/stability-and-bifurcation/stability-of-linear-systems/eq-mul-prod-range.md): for $0<k<n$ the multipliers for $b_{2k}$ relative to $b_{2k-2}$ are $1/[4k(n-k)]$.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=134), AMS GSM 140, §4.2, pp. 123–124: (4.68) gives the pre-resonance recurrence; the sentence immediately before (4.70) gives the resonant equation and (4.70) the logarithm coefficient. Only $b_0=1$ is needed from the normalization in (4.69), not its printed Pochhammer expression for the other coefficients.
