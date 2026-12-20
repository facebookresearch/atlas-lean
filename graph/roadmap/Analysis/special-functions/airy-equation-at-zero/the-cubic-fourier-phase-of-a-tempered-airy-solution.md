# The cubic Fourier phase of a tempered Airy solution

On Schwartz functions $\varphi$ on $\mathbb R$ use the transform $\widehat\varphi(\xi)=\int_{\mathbb R}e^{-ix\xi}\varphi(x)\,dx$. Let $y\in\mathcal S'(\mathbb R)$ be a complex tempered distribution, with $y''$ its second derivative by duality, $\langle y'',\varphi\rangle=\langle y,\varphi''\rangle$, with $xy$ its product with the coordinate function, $\langle xy,\varphi\rangle=\langle y,x\varphi\rangle$, and with $\widehat y$ its transform by duality, $\langle\widehat y,\varphi\rangle=\langle y,\widehat\varphi\rangle$. Then $y''=xy$ if and only if

$$\widehat y(\xi)=C\exp(i\xi^3/3)\quad\text{for some }C\in\mathbb C,$$

where the right side is the tempered distribution given by this bounded continuous function. Each such $y$ is the smooth function

$$y(x)=\frac{C}{2\pi}\int_{\mathbb R}\exp\bigl(i(\xi^3/3+x\xi)\bigr)\,d\xi,$$

an oscillatory integral, read as the limit of the integrals over $[-R,R]$ as $R\to\infty$, not as an absolutely convergent one.

## Depends on

- [Airy’s ordinary differential equation](airy-equation.md)
- [Tempered distribution](../../distributions/tempered-distributions/definitions-and-examples/tempered-distribution.md)
- [Partial derivatives are continuous linear operators on the Schwartz space](../../distributions/tempered-distributions/definitions-and-examples/differentiation-is-continuous-on-schwartz-space.md)
- [Regular tempered distributions of polynomially weighted integrable functions](../../distributions/tempered-distributions/definitions-and-examples/regular-tempered-distribution.md)
- [Fourier transform on the Schwartz space](../../harmonic-analysis/fourier-transform/fourier-transform-clm.md)

## Proof depends on

- [The full derivative of a distribution](../../distributions/distributional-derivatives/exists-fderiv-distribution.md)
- [Fourier inversion formula](../../harmonic-analysis/fourier-transform/fourier-inv-fourier-eq.md)

## Remarks

The source's claims beyond the statement above. Every classical solution of $y''=xy$ that is not a multiple of this profile grows superexponentially as $x\to+\infty$ (Ivrii, §5.3.7, p. 204).

## Expansion

- Derivative rules for the transform on $\mathcal S'(\mathbb R)$: $\widehat{y'}=i\xi\,\widehat y$ and $\widehat{xy}=i\,(\widehat y)'$ (on Schwartz functions: Ivrii, Theorem 5.2.3(iii)–(iv), p. 185; on tempered distributions, in the $2\pi$-frequency convention: Mathlib `lineDerivOp_fourier_eq`, `fourier_lineDerivOp_eq`).
- Injectivity of the transform on $\mathcal S'(\mathbb R)$, from Fourier inversion on Schwartz functions.
- Multiplication by a smooth function whose derivatives all grow at most polynomially is continuous on $\mathcal S(\mathbb R)$, hence acts on $\mathcal S'(\mathbb R)$, with the product rule for derivatives.
- A tempered distribution on $\mathbb R$ with zero derivative is a constant function.
- Uniform convergence on compact sets of the truncated integrals $\int_{-R}^{R}\exp(i(\xi^3/3+x\xi))\,d\xi$, with a bound linear in $|x|$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=214), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026): §5.2.1, p. 184, for the normalization of the transform; §11.2.3, Definition 11.2.5, p. 337, for the transform by duality; §5.3.7, p. 204, for the growth remark.
- The mathlib Community, *mathlib4*, [`TemperedDistribution.fourier_apply`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Distribution/TemperedDistribution.lean#L482): the Fourier transform on the tempered dual, in the $2\pi$-frequency convention; not the Airy classification.
- The main result is derived here.
