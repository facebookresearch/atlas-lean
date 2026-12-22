# Periodic potentials from a normalized heat diagonal

Fix a time $\beta>0$ on the circle $\mathbb T=\mathbb R/(2\pi\mathbb Z)$ with probability measure $d\mu=dx/(2\pi)$. For a real bounded measurable potential $V$, let $K_t^V$ be the continuous integral kernel, relative to $\mu$, of $e^{-tH_V}$, where $H_V=-\partial_x^2+V$ with periodic boundary conditions. The observation is a *spatial density at just one time*:

$$n_V(x)=K_\beta^V(x,x)/Z_V,\qquad Z_V=\int K_\beta^V(y,y)\,d\mu(y).$$

The density determines $V$ up to an additive constant and almost-everywhere equality. More precisely, suppose $\operatorname{ess\,osc}V,\operatorname{ess\,osc}W\le M$. For $f$ write $f_k=\int f(x)e^{-ikx}\,d\mu(x)$ and $\|f\|_s^2=\sum_{k\ne0}|k|^{2s}|f_k|^2$, omitting the constant. Then

$$c_\beta e^{-\beta M}\|V-W\|_{-1}\ \le\ \|n_V-n_W\|_1\ \le\ C_\beta e^{\beta M}\|V-W\|_{-1}.$$

Here the density norm is the mean-zero $H^1$ norm, **not** an $L^1$ norm. One can take, with $\Theta(v)=\sum_{j\in\mathbb Z} e^{-\beta(j+v)^2}$ and $Z_0=\Theta(0)$,

$$c_\beta=2(1-e^{-\beta/2})\min_{[0,1]}\Theta/Z_0,\qquad C_\beta=4\max_{[0,1]}\Theta/Z_0.$$

These are positive finite bounds, not claimed optimal. In particular $n_V\in H^1$, and the inverse estimate is on the image of the density map, not an assertion that every positive $H^1$ density is attained. The derivative at a constant potential multiplies the $k$-th nonconstant Fourier mode by $-\beta m_k$, where $m_k=Z_0^{-1}\int_0^1e^{-\beta k^2u(1-u)}\Theta(ku)\,du$, with $k^2 m_k\to2/\beta$ as $|k|\to\infty$.

## Depends on

- [The circle $\mathbb{R}/2\pi\mathbb{Z}$](../../../harmonic-analysis/fourier-series/fourier-coefficients/convolutions-and-translates-on-the-circle/t.md)
- [Dual Sobolev space H^{-1}(U)](../../../function-spaces/sobolev-spaces-and-variational-foundations/dual-sobolev-space-h-minus-one.md)

## Proof depends on

- [Heat Duhamel](heat-duhamel.md)
- [Brownian bridge from x to y](../../../../Probability/stochastic-calculus/markov-properties-and-paths-of-brownian-motion/strong-markov-property-and-reflection-principle/brownian-bridge-barriers/brownian-bridge.md)
- [Fourier series of a square-integrable function converge in L²](../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/fourier-series-converges-in-l2.md)
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Related topics

- [Hohenberg–Kohn theorem](../../../../Chemistry/quantum-chemistry-and-spectroscopy/density-functional-theory/hohenberg-kohn-theorem.md): a ground-state one-particle density identifies an external potential under different hypotheses; the observable and the quantitative stability norms above are different.

## Expansion

A good expansion links pages for:

- The free-loop covariance multiplier and its Fourier bounds.
- Comparison of loop variances along a line of potentials and the resulting two-sided Sobolev estimate.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=111), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §3.1.2, (3.1.9), printed p. 101, and [(3.1.14)–(3.1.15)](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=113), printed p. 103, for the normalized free Gaussian on the line and its convolution action. The main result is derived here.
