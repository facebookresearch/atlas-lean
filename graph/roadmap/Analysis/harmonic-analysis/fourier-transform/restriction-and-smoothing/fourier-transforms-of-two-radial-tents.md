# Fourier kernels of linear and squared radial tapers in three dimensions

Let $a>0$ and let $f_j(x)=(a-|x|)_+^j$ on $\mathbb R^3$ for $j=1,2$, where $t_+=\max(t,0)$, and $|x|$, $x\cdot\xi$ and $dx$ are the Euclidean norm, dot product and Lebesgue measure. Write $\widehat f(\xi)=\int_{\mathbb R^3}e^{-ix\cdot\xi}f(x)\,dx$. For $\rho=|\xi|>0$ and $z=a\rho$,

$$
\widehat f_1(\xi)=\frac{4\pi}{\rho^4}\bigl(2-2\cos z-z\sin z\bigr),\qquad
\widehat f_2(\xi)=\frac{8\pi}{\rho^5}\bigl(2z+z\cos z-3\sin z\bigr).
$$

At $\xi=0$ their values are $\pi a^4/3$ and $2\pi a^5/15$, respectively. With the inverse transform $\check f(\xi)=(2\pi)^{-3}\int_{\mathbb R^3}e^{ix\cdot\xi}f(x)\,dx$, the inverse transforms of the two radial cutoffs are $\check f_j=(2\pi)^{-3}\widehat f_j$ at every $\xi\in\mathbb R^3$.

## Depends on

- [Fourier eq integral](fourier-eq-integral.md)
- [Fourier Inv eq integral](fourier-inv-eq-integral.md)
- [Real $n$-space with the Euclidean norm](../../../function-spaces/radial-sobolev-embedding/rn.md)

## Proof depends on

- [Fourier transforms under an invertible linear change of variables](../fourier-transform-of-dilations/fourier-transforms-under-an-invertible-linear-change.md)
- [Change of variables on an injective differentiable image](../../../real-functions/multivariable-calculus/change-of-variables-on-an-injective-differentiable-image.md)
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md)

## Expansion

A good expansion links:

- integration in spherical coordinates on $\mathbb R^3$, with Jacobian $r^2\sin\theta$ (no page yet; it follows from [Change of variables on an injective differentiable image](../../../real-functions/multivariable-calculus/change-of-variables-on-an-injective-differentiable-image.md));
- invariance of Lebesgue integrals on $\mathbb R^3$ under orthogonal maps, as in [Fourier transforms under an invertible linear change of variables](../fourier-transform-of-dilations/fourier-transforms-under-an-invertible-linear-change.md), used to rotate $\xi$ onto the third axis and for $x\mapsto-x$;
- the Fourier transform of an integrable radial function on $\mathbb R^3$ as the one-variable integral $\frac{4\pi}{\rho}\int_0^\infty r f(r)\sin(\rho r)\,dr$ (no page yet);
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md), for the integrals $\int_0^a r(a-r)^j\sin(\rho r)\,dr$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=207), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026). Problems to §§5.1–5.2, Problem 8(b)–(c), p. 197, for the two radial functions. Definition 5.2.A.1, p. 189, for the multidimensional Fourier transform and its inverse; with $\kappa=1$ the book puts $(2\pi)^{-n}$ on the forward transform, whereas this page uses the unscaled forward integral and puts $(2\pi)^{-3}$ on the inverse. The main result is derived here.
