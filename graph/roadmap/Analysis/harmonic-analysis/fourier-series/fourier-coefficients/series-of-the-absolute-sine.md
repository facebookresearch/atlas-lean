# The Fourier series of the absolute value of the sine

For every real $x$

$$
|\sin x|=\frac2\pi-\frac4\pi\sum_{m\ge1}\frac{\cos(2mx)}{4m^2-1}.
$$

The series converges absolutely and uniformly on $\mathbb R$. For $x=0$ it gives $\sum_{m\ge1}1/(4m^2-1)=1/2$.

The Fourier coefficients of $|\sin x|$ for the period $2\pi$ are $2/(\pi(1-k^2))$ for even $k$ and $0$ for odd $k$.

## Depends on

- [Fourier coefficient on the additive circle](../fourier-basis-of-the-circle/coefficient.md)

## Proof depends on

- [Uniform convergence from summable Fourier coefficients](../convergence-of-fourier-series/uniform-sum-from-summable-fourier-coefficients.md)
- [Convergence of the shifted $p$-series](../../../sequences-and-series/convergence/shifted-p-series.md), for the summability of the coefficients, as $4m^2-1\ge3m^2$; the value $\sum_{m\ge1}1/(4m^2-1)=1/2$ also follows by telescoping, $\frac1{4m^2-1}=\frac12\bigl(\frac1{2m-1}-\frac1{2m+1}\bigr)$

## Expansion

The proof computes the coefficients with a product formula for sine and cosine. No further steps need pages.

## Sources

The series is classical. The proof is given in the description of this change.
