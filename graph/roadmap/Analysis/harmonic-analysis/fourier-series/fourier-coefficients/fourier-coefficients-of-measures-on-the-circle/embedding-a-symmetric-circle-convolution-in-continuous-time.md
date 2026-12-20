# Embedding a symmetric circle convolution in continuous time

Let $\mu$ be a Borel probability measure on $\mathbb T=\mathbb R/(2\pi\mathbb Z)$ invariant under $x\mapsto-x$. Write $a_n=\int e^{inx}\,d\mu(x)$ for $n\in\mathbb Z$, so $a_0=1$ and $a_{-n}=a_n$ is real. We seek symmetric probability measures $\mu_t$, $t\ge0$, weakly continuous in $t$, such that $\mu_0=\delta_0$, $\mu_1=\mu$ and $\mu_t*\mu_s=\mu_{t+s}$. Here convolution adds angles modulo $2\pi$.

Such an embedding exists **if and only if** both tests below hold:

1. $a_n>0$ for every integer $n$.
2. With $\psi_n=-\log a_n$ and $b_n=(\psi_{n+1}+\psi_{n-1}-2\psi_n)/2$, every Toeplitz matrix $(b_{j-k})_{0\le j,k\le N}$ is positive semidefinite, for every $N\ge0$.

When these tests pass, the embedding is unique **within the symmetric class**, and $\widehat\mu_t(n)=e^{-t\psi_n}$. There is a unique finite positive even measure $\nu$ on $\mathbb T$ with $\widehat\nu(n)=b_n$. Write $D=\nu(\{0\})$ and $d\Lambda(x)=d\nu(x)/(1-\cos x)$ off zero, with $\Lambda(\{0\})=0$. The multiplier exponent is exactly

$$
 \psi_n=D n^2+\int_{\mathbb T\setminus\{0\}}(1-\cos(nx))\,d\Lambda(x).
$$

Here $D$ is the coefficient of circle heat evolution; $\Lambda$ is an even jump measure, finite away from zero with $\int(1-\cos x)d\Lambda<\infty$. Both parts are determined by the one-step law. In particular

$$
 D=\lim_{N\to\infty}\frac1N\sum_{n=1}^N b_n.
$$

Strict positivity of the Fourier multipliers alone is not sufficient.

## Depends on

- [Convolution of probability measures](../../../../../Probability/statistical-estimation/bootstrap-and-the-mallows-metric/conv.md): the convolution $\mu_t*\mu_s$ is the one on the group $\mathbb R/(2\pi\mathbb Z)$ with its quotient norm.
- [Fourier coefficients of a measure on the circle](fourier-coeff-measure.md) gives the coefficients $a_n$ and $\widehat\mu_t(n)$, with the positive sign in the exponent. Weak continuity in $t$ means that $t\mapsto\int f\,d\mu_t$ is continuous for every continuous $f$ on $\mathbb T$.

## Proof depends on

- [Fubini's theorem for iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Fejér's theorem: uniform convergence of Cesàro–Fourier means](../../summability-kernels/fej-r-kernel-and-fej-r-s-theorem/fejer-uniform-convergence.md)
- [Prokhorov's theorem: tight sets of probability measures are relatively compact](../../../../../Probability/convergence-of-measures/prokhorov-theorem-on-a-polish-space.md)
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Expansion

A good expansion links:

- a page defining a weakly continuous convolution semigroup of probability measures on $\mathbb T$ and an embedding of $\mu$ in one;
- a page for the product rule $\widehat{\eta*\xi}(n)=\widehat\eta(n)\widehat\xi(n)$ for finite measures on $\mathbb T$;
- a page for the uniqueness of a finite Borel measure on $\mathbb T$ with given Fourier coefficients;
- a page for weak convergence of measures of bounded mass on $\mathbb T$ from convergence of every Fourier coefficient;
- a page for the representation of a positive semidefinite Toeplitz sequence as the Fourier coefficients of a finite positive measure on $\mathbb T$;
- a page for compound Poisson probability measures on $\mathbb T$ and their Fourier coefficients.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=172), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §4.5, (4.5.18)–(4.5.22), printed p. 162, for normalization and orthogonality of the Fourier characters. The main result is derived here.
