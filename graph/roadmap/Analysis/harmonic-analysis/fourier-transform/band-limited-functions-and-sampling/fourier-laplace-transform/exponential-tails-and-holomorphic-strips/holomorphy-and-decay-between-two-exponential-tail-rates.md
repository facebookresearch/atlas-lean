# Holomorphy and decay between two exponential tail rates

Let $u:\mathbb R\to\mathbb C$ be Lebesgue measurable, and fix real rates $a<b$ and a constant $C>0$ such that $|u(x)|\le Ce^{-ax}$ for $x\le0$ and $|u(x)|\le Ce^{-bx}$ for $x\ge0$. Use the transform $F(z)=(2\pi)^{-1}\int_{\mathbb R}u(x)e^{-ixz}\,dx$. The integral converges absolutely and $F$ is holomorphic on $a<\operatorname{Im}z<b$. For every $\varepsilon>0$ with $a+\varepsilon\le b-\varepsilon$, $F(z)\to0$ as $|z|\to\infty$ within $a+\varepsilon\le\operatorname{Im}z\le b-\varepsilon$. The negative and positive halves of the integral require $\operatorname{Im}z>a$ and $\operatorname{Im}z<b$, respectively, under these bounds; no convergence on either edge of the open strip is asserted.

## Depends on

- [Fourier–Laplace transform](../fourier-laplace.md): the linked convention has $e^{-2\pi i xw}$ and no prefactor. Wherever the integral converges, take $w=z/(2\pi)$ and divide its value by $2\pi$.
- [Fréchet derivative at a point](../../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Measurable function](../../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md): use the Lebesgue σ-algebra on the real line and the Borel σ-algebra on the complex plane.
- [Bochner integral](../../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md): the exponential envelope makes the complex integral absolutely convergent in the stated region; a default value outside the integrable case is not a boundary value.

## Proof depends on

- [Norm of an integral](../../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md): at height $\eta=\operatorname{Im}z$, the integrand is bounded in modulus by $Ce^{(\eta-a)x}$ on the left and $Ce^{-(b-\eta)x}$ on the right. Every closed interior substrip has a common integrable exponential envelope.
- [The Fourier–Laplace transform of an integrable compactly supported function is entire](../differentiable-fourier-laplace.md): truncate the input to a finite interval, where it is integrable. These truncated transforms are entire, without any claim of compact support for the original input.
- [Locally uniform limits of holomorphic functions are holomorphic](../../../../../complex-analysis/cauchy-theory/locally-uniform-limit-of-holomorphic.md): the integrals of the common tail envelope tend to zero as the truncation radius increases, giving locally uniform convergence of the entire transforms.
- [Upper-half-plane analyticity of a causal linear susceptibility](../../../../../../Physics/fields-electromagnetism/causality-and-dispersion-relations/causal-linear-susceptibility-analyticity.md): fix a closed interior height interval $[A,B]$. On $t>0$ take $u(t)e^{Bt}$ and $u(-t)e^{-At}$, extended by zero on the negative ray. Their real and imaginary parts are causal $L^1\cap L^2$ kernels. Apply the closed-upper-half-plane decay to their responses at $-z+iB$ and $z-iA$, respectively, and recombine with the factor $1/(2\pi)$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=201), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Appendix 5.2.B, introduction (a), (5.2.B.1)–(5.2.B.2) and the statement immediately following, p. 191. Ivrii states convergence, holomorphy and closed-substrip decay; absolute convergence follows from (5.2.B.2). The proof inputs above give an independent verification.
