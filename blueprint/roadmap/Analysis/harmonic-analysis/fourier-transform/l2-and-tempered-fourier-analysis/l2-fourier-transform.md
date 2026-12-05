# The unitary $L^2$ Fourier transform

Let $E$ be a finite-dimensional real inner-product space with its Borel structure and Lebesgue measure normalized so an orthonormal unit cube has measure $1$, and let $F$ be a complete complex inner-product space. The Fourier transform $\mathcal F_2$ is the complex-linear isometric equivalence from $L^2(E;F)$ to itself obtained by extending the Fourier transform on Schwartz functions along their dense inclusion into $L^2(E;F)$. Density also makes it the unique continuous extension.

On Schwartz functions the forward transform is $\mathcal F f(w)=\int_E e^{-2\pi i\langle v,w\rangle} f(v)\,dv$, where the exponential acts by complex scalar multiplication. Its inverse agrees on the same dense subspace with the transform using the positive sign in the exponential. In particular, taking $E=\mathbb R^n$ and $F=\mathbb C$ gives the unitary transform in the cycles-per-unit convention.

## Sources

- The mathlib Community, [LpSpace.lean at `fc4f59e5`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Fourier/LpSpace.lean#L32-L54), `MeasureTheory.Lp.fourierTransformₗᵢ`; [agreement on Schwartz functions](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Fourier/LpSpace.lean#L97-L114), `SchwartzMap.toLp_fourier_eq` and `SchwartzMap.toLp_fourierInv_eq`.
- The mathlib Community, [FourierTransform.lean at `fc4f59e5`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Fourier/FourierTransform.lean#L434-L456), `Real.fourier_eq'` and `Real.fourierInv_eq'` for the two exponential kernels.
