# Fourier sine series of the semicircle ramp

**Lemma (Ivrii, §6.5.2, Example 6.5.1, pp. 233–234; §4.4.3, Theorem 4.4.3, p. 155).** At every angle $0<\theta<\pi$, the Fourier sine series of the ramp $\theta\mapsto\pi-\theta$ satisfies

$$\sum_{n=1}^{\infty}\frac{2}{n}\sin(n\theta)=\pi-\theta.$$

**Proof.** Use the odd continuation of the ramp on $(-\pi,\pi)$ and then extend it with period $2\pi$, as in §4.5.3. Its Fourier series has only sine terms. For each positive integer $n$, the sine coefficient in (4.5.12) is the integral evaluated in Example 6.5.1:

$$b_n=\frac{2}{\pi}\int_0^\pi(\pi-t)\sin(nt)\,dt=\frac{2}{n}.$$

The continuation is piecewise continuously differentiable and is continuous at each $\theta$ in the open interval $(0,\pi)$. Theorem 4.4.3 therefore gives the stated sum at every such angle.

## Proof depends on

- [Dirichlet–Jordan theorem on pointwise convergence of Fourier series](../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/dirichlet-pointwise-convergence.md)

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=243), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026), §6.5.2, Example 6.5.1, pp. 233–234 (ramp data and sine coefficients); §4.5.3, p. 159, (4.5.10)–(4.5.12) (odd continuation and sine coefficients); §4.4.3, Theorem 4.4.3, p. 155 (pointwise convergence at continuity points).
