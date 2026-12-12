# Fourier kernels of linear and squared radial tapers in three dimensions

Let $a>0$ and let $f_j(x)=(a-|x|)_+^j$ on $\mathbb R^3$ for $j=1,2$, where $t_+=\max(t,0)$ and $|x|$ is the Euclidean norm. Write $\widehat f(\xi)=\int_{\mathbb R^3}e^{-ix\cdot\xi}f(x)\,dx$. For $\rho=|\xi|>0$ and $z=a\rho$,

$$
\widehat f_1(\xi)=\frac{4\pi}{\rho^4}\bigl(2-2\cos z-z\sin z\bigr),\qquad
\widehat f_2(\xi)=\frac{8\pi}{\rho^5}\bigl(2z+z\cos z-3\sin z\bigr).
$$

At $\xi=0$ their values are $\pi a^4/3$ and $2\pi a^5/15$, respectively. With inverse-transform normalization $(2\pi)^{-3}$, the inverse Fourier kernels of the two radial cutoffs $f_j$ are $(2\pi)^{-3}\widehat f_j$.

## Depends on

- [Fourier eq integral](fourier-eq-integral.md): the forward integral uses angular frequency without a prefactor. Both tapers are bounded and compactly supported.
- [Fourier Inv eq integral](fourier-inv-eq-integral.md): the inverse integral has the opposite phase and a factor $(2\pi)^{-3}$. Evenness of the tapers removes the change of sign.

## Proof depends on

- [Fourier transforms under an invertible linear change of variables](../fourier-transform-of-dilations/fourier-transforms-under-an-invertible-linear-change.md): an orthogonal change of variables has absolute determinant one and leaves $f_j$ unchanged. Rotate $\xi$ to the polar axis.
- [Change of variables on an injective differentiable image](../../../real-functions/multivariable-calculus/change-of-variables-on-an-injective-differentiable-image.md): in spherical coordinates the Jacobian is $r^2\sin\theta$. The polar-axis and angular-cut exceptions have volume zero. Integrating the azimuth and then substituting $v=\cos\theta$ gives angular integral $2\pi\int_{-1}^1e^{-ir\rho v}\,dv=4\pi\sin(r\rho)/(r\rho)$. Thus for $\rho>0$ the transform is $4\pi I_j/\rho$, where $I_j=\int_0^a r(a-r)^j\sin(\rho r)\,dr$. At zero use $4\pi\int_0^a r^2(a-r)^j\,dr$ directly.
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): integrating $I_1$ by parts twice gives $\rho^3 I_1=2(1-\cos z)-z\sin z$. With $\rho$ fixed, $\partial_a I_2=2I_1$ since the moving endpoint contributes zero. Integrate from $a=0$ to obtain $\rho^4 I_2=4z+2z\cos z-6\sin z$. The zero-frequency integrals above evaluate by polynomial integration.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=207), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Problems to §§5.1–5.2, Problem 8(b)–(c), printed p. 197. Computing these two radial transforms is posed as an exercise, explicitly allowing dimension three. For the angular reduction see Example 5.2.A.4, (5.2.A.8), p. 190, and for the forward and inverse normalizations see Definition 5.2.A.1, p. 189. The displayed forward transform is the unscaled integral.
