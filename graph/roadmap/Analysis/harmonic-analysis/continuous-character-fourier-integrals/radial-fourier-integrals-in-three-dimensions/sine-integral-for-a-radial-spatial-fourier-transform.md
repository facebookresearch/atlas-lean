# Sine integral for a radial spatial Fourier transform

Let $u(x)=f(|x|)$ on $\mathbb R^3$, where $f$ is measurable and $\int_0^\infty |f(r)|r^2\,dr<\infty$. Use angular frequency and the forward normalization $\widehat u(\xi)=(2\pi)^{-3}\int_{\mathbb R^3} e^{-i\xi\cdot x}u(x)\,dx$. The transform is radial. For $k=|\xi|>0$,

$$\widehat u(\xi)=\frac{1}{2\pi^2k}\int_0^\infty rf(r)\sin(kr)\,dr.$$

The integral is absolutely convergent: $|\sin(kr)|\le kr$. The displayed expression is for nonzero frequency; the defining Fourier integral itself has no division by $k$.

## Depends on

- [Conjugate-character scalar formula of the Fourier integral](../fourier-integral-apply.md): use the character $x\mapsto e^{i\xi\cdot x}$, with the forward scalar factor $(2\pi)^{-3}$.

## Proof depends on

- [Change of variables to spherical coordinates](../../../real-functions/multivariable-calculus/integral-comp-spherical-symm.md): an orthogonal change of variables preserves volume and the radial profile; choose the polar axis along $\xi$. The phase becomes $-ikr\cos\varphi$ and the volume factor is $r^2\sin\varphi$.
- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/iterated-integrals/integral-integral-swap.md): absolute integrability permits integrating first in the two angles. The azimuth contributes $2\pi$.
- [Integral of a derivative on an ordered interval](../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): the substitution $v=\cos\varphi$ changes the remaining angular integral to $\int_{-1}^1e^{-ikrv}\,dv=2\sin(kr)/(kr)$ for $r>0$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=200), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §5.2.A, Definition 5.2.A.1 with $\kappa=1$ and Remark 5.2.A.1, (5.2.A.1), p. 189; Example 5.2.A.4, its spherical-coordinate calculation and (5.2.A.8), p. 190.
- Pinned Mathlib: [volume preservation by a linear isometry equivalence](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Haar/InnerProductSpace.lean#L148-L156) justifies expressing the integral in a rotated orthonormal frame.
