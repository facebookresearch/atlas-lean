# The cosines $\cos(n\pi x/L)$, $n\ge0$, form an orthogonal basis of $L^2(0,L)$

Let $L>0$ and $\psi_n(x)=\cos(n\pi x/L)$ for integers $n\ge0$. In the complex Hilbert space $L^2(0,L;\mathbb C)$ for Lebesgue measure, the $\psi_n$ are pairwise orthogonal, $\|\psi_0\|^2=L$ and $\|\psi_n\|^2=L/2$ for $n\ge1$, and their linear span is dense. Hence $\sqrt{1/L}\,\psi_0$ and $\sqrt{2/L}\,\psi_n$, $n\ge1$, form an orthonormal basis, and every $f\in L^2(0,L;\mathbb C)$ is the $L^2$-convergent sum

$$f=\sum_{n\ge0}\frac{\int_0^Lf(x)\,\psi_n(x)\,dx}{\|\psi_n\|^2}\,\psi_n.$$

## Depends on

- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Complex cosine](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-cosine.md): at real arguments.

## Proof depends on

- [Odd and even extensions from an interval to the circle of twice its length](odd-and-even-extensions-to-the-circle-of-length-2l.md): the even extension and the expansion of $\psi_n$ in characters.
- [Fourier Hilbert basis on a circle](../../fourier-basis-of-the-circle/basis.md): with $T=2L$.
- [Normalized Haar measure on the additive circle](../../fourier-basis-of-the-circle/normalized-haar.md): on $\mathbb R/2L\mathbb Z$ it is $dx/(2L)$ on one period.
- [Coordinates in the circle Fourier basis](../../fourier-basis-of-the-circle/coordinates.md): the coordinates of the even extension are its Fourier coefficients.
- [Expansion in a Hilbert basis](../../../../../Analysis/hilbert-spaces/orthogonal-systems-and-general-orthogonal-series/hilbert-basis-expansion.md): for the normalized cosines.
- [Change of variables on an injective differentiable image](../../../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md): with $x\mapsto-x$, the reflection step on $(-L,0)$.
- An orthogonal family with dense span, once normalized, is an orthonormal basis (plain text).

## Expansion

- Formalize the cosine orthogonal basis of $L^2(0,L)$.

## Sources

- The result is derived here.
