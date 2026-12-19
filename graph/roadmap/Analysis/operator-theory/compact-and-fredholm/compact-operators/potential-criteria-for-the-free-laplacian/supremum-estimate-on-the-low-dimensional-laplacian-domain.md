# Supremum estimate on the low-dimensional Laplacian domain

Let $H_0=-\Delta$ on $L^2(\mathbb R^n;\mathbb C)$, $1\le n\le3$, with domain $H^2(\mathbb R^n)$. Each $u\in H^2(\mathbb R^n)$ has a continuous representative tending to zero as $|x|\to\infty$. For every $a>0$ there exists $b_a>0$, independent of $u$, such that

$$\|u\|_\infty\le a\|H_0u\|_2+b_a\|u\|_2.$$


## Depends on

- [Fourier realization of the negative Laplacian](../../../integral-and-multiplication/free-laplacian/fourier-realization-of-the-negative-laplacian.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Sobolev class `W^{k,p}(U)`](../../../../function-spaces/sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)

## Proof depends on

- [Hölder's inequality for functions with values in $[0, \infty]$](../../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md): factor the momentum amplitude as $(|p|^2+\gamma^2)^{-1} (|p|^2+\gamma^2)\widehat u(p)$. The first factor has finite $L^2$ norm precisely in dimensions below four, since its squared radial tail is of order $r^{n-5}$.
- [Plancherel inner-product identity on $L^2$](../../../../harmonic-analysis/time-frequency-representations/plancherel-inner-product-identity.md): in angular frequency $p=2\pi\xi$, the second factor has norm at most $\|H_0u\|_2+\gamma^2\|u\|_2$. The first factor has norm proportional to $\gamma^{n/2-2}$. Letting $\gamma$ grow makes the coefficient of $\|H_0u\|_2$ arbitrarily small.
- [Fubini's theorem for iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md): for the unitary angular transform $U$, put $v=Uu$ and $J(x)=(2\pi)^{-n/2}\int e^{ix\cdot p}v(p)\,dp$. Pair $J$ with a Schwartz test $\varphi$ in dimension $n$ using $|v(p)\varphi(x)|$ as an integrable majorant before applying Plancherel to $v$ and $U\varphi$.
- [Change of variables on an injective differentiable image](../../../../real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md): with $C$ the forward cycle-frequency integral, use $U\varphi(p)=(2\pi)^{-n/2}C\varphi(p/(2\pi))$ and $J(x)=(2\pi)^{-n/2}Cv(-x/(2\pi))$. The Jacobian $(2\pi)^n$ cancels the squared normalization in Plancherel.
- [A regular tempered distribution determines its function almost everywhere](../../../../distributions/tempered-distributions/definitions-and-examples/regular-distribution-determines-function.md): use the weight $(1+|x|^2)^{-2}\in L^1\cap L^2$ for $n\le3$ to compare the bounded $J$ and the square-integrable $u$ by their Schwartz pairings.
- [Smooth compactly supported functions are dense in $L^p$](../../../../../MeasureTheory/lp-spaces/density-of-smooth-functions-in-l/dense-has-compact-support-cont-diff.md): approximate the integrable amplitude in $L^1$ by smooth compactly supported functions. The absolute-integral bound makes their inverse transforms converge uniformly.
- [Fourier transform on the Schwartz space](../../../../harmonic-analysis/fourier-transform/fourier-transform-clm.md): the inverse transforms of these Schwartz amplitudes are Schwartz and therefore continuous and vanishing at infinity; their uniform limit has both properties.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=269), 2nd ed., AMS Graduate Studies in Mathematics 157, §10.1, Lemma 10.1 and (10.2), p. 257; the Fourier multiplier realization is (7.31)–(7.32), p. 198, and the Fourier decay input is Lemma 7.7, (7.13), p. 191.
- For the transform decay used in the proof, see [pinned Mathlib on real inner-product spaces](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Fourier/RiemannLebesgueLemma.lean#L175-L182).
- Pinned Mathlib: [testing the distributional Laplacian](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Distribution/TemperedDistribution.lean#L436-L442), [density of compactly supported Schwartz tests](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Distribution/SchwartzSpace/CompactSupport.lean#L104-L106), [its Fourier multiplier](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Distribution/FourierMultiplier.lean#L205-L208), [agreement with the $L^2$ Fourier transform](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Fourier/LpSpace.lean#L118-L121), and [almost-everywhere uniqueness from compactly supported test pairings](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Distribution/AEEqOfIntegralContDiff.lean#L192-L199).
