# Recovering point-source ages from a circle heat snapshot

Fix a known diffusivity $\kappa>0$ on $\mathbb T=\mathbb R/(2\pi\mathbb Z)$. Suppose one final temperature is a finite sum of heat evolutions, under $\partial_t u=\kappa\,\partial_x^2u$, of point injections, with no additional background. Group injections by the time elapsed before the snapshot: write the distinct positive ages as $t_1<\cdots<t_J$. At age $t_j$ let $\mu_j=\sum_{h=1}^{m_j} c_{jh}\delta_{x_{jh}}$ with complex (in particular, possibly signed real) strengths. Within each age, combine strengths at identical angles modulo $2\pi$ and discard zero coefficients and empty ages. The same angle may occur at several different ages.

The positive Fourier coefficients $b_n$ of the final temperature, even with **any finite set omitted**, determine every remaining $t_j$, $x_{jh}$ and $c_{jh}$ up to reordering. Neither the number of ages nor a bound on the number of sources is needed for uniqueness. With the Fourier convention $e^{-inx}$ and the snapshot density taken with respect to $dx/(2\pi)$, the data are

$$
 b_n=\sum_{j=1}^J e^{-\kappa t_j n^2}\sum_{h=1}^{m_j}c_{jh}e^{-inx_{jh}}.
$$

For a nonempty configuration set $\log0=-\infty$. Its youngest age and associated mass at any angle $x$ are

$$
 t_1=-\frac1\kappa\limsup_{n\to\infty}\frac{\log |b_n|}{n^2},\qquad
 \mu_1(\{x\})=\lim_{N\to\infty}\frac1N\sum_{n=n_0}^{n_0+N-1} e^{\kappa t_1 n^2} b_n e^{inx},
$$

where $n_0$ is any positive index beyond the finite omissions. Subtract this age’s **exact** Fourier contribution and apply the same formulas to the residual. An eventually zero residual is equivalent to there being no remaining injection. The conclusions concern exact data, not stability under observational noise. If $\kappa$ is unknown, the snapshot determines only the products $\kappa t_j$, together with the reduced positions and strengths: one common rescaling of all ages against $\kappa$ is undetectable.

## Depends on

- [The circle $\mathbb{R}/2\pi\mathbb{Z}$](../../../harmonic-analysis/fourier-series/fourier-coefficients/convolutions-and-translates-on-the-circle/t.md): angles are taken modulo $2\pi$, and the snapshot density is taken with respect to the normalised measure $dx/(2\pi)$ on it.
- [Fourier coefficients of a measure on the circle](../../../harmonic-analysis/fourier-series/fourier-coefficients/fourier-coefficients-of-measures-on-the-circle/fourier-coeff-measure.md): a point injection of strength $c$ has mass $c$ at its angle. We use the negative-exponential Fourier convention, the opposite index to the linked measure convention; for complex data this change is not generally complex conjugation. Its $n$th coefficient is $c e^{-inx}$. This normalization also gives $b_n=\int u(x)e^{-inx}\,dx/(2\pi)$ for a final density $u$.

## Proof depends on

- [Fourier series of a square-integrable function converge in L²](../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/fourier-series-converges-in-l2.md)
- [Cauchy–Schwarz inequality in an inner product space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Expansion

A good expansion links:

- [Parameter derivative of an integral under a dominated derivative](../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md), for the time derivative of a Fourier coefficient.
- [Weierstrass M-test](../../../sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/tendsto-uniformly-on-tsum-nat.md), for the smoothness of the circle heat kernel series at positive times.
- A page defining a heat evolution of a point injection on the circle and stating that its $n$th Fourier coefficient at age $t$ is $c\,e^{-iny}e^{-\kappa n^2t}$, with the circle heat kernel series as an example.
- A page for the invertibility of a square Vandermonde matrix at distinct complex nodes.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=172), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §4.5, (4.5.18)–(4.5.22), printed p. 162, for the complex Fourier modes and coefficients, and §6.1.1, (6.1.4)–(6.1.5), printed p. 209, for the decay factor of a separated heat mode, which fixes the normalisation of the diffusivity $\kappa$ in $\partial_t u=\kappa\,\partial_x^2u$.

The main result is derived here.
