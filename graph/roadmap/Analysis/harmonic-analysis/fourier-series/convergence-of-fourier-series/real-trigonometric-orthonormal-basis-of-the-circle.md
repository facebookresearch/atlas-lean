# The functions $1$, $\sqrt2\cos(nx)$, $\sqrt2\sin(nx)$ form an orthonormal basis of real $L^2$ of the circle

Let $\mathbb T=\mathbb R/2\pi\mathbb Z$ with probability measure $d\mu=dx/(2\pi)$. In the real Hilbert space $L^2(\mu;\mathbb R)$ the functions $1$, $\sqrt2\cos(nx)$ and $\sqrt2\sin(nx)$, $n\ge1$, are orthonormal and have dense real linear span. Hence every real $f\in L^2(\mu;\mathbb R)$ is the $L^2$-convergent sum

$$f=\int f\,d\mu+\sum_{n\ge1}\Bigl(2\int f(x)\cos(nx)\,d\mu(x)\Bigr)\cos(nx)+\sum_{n\ge1}\Bigl(2\int f(x)\sin(nx)\,d\mu(x)\Bigr)\sin(nx).$$

## Depends on

- [The circle $\mathbb{R}/2\pi\mathbb{Z}$](../fourier-coefficients/convolutions-and-translates-on-the-circle/t.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Complex cosine](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-cosine.md) and [Complex sine](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-sine.md): at real arguments.

## Proof depends on

- [Orthonormality of the circle characters](../fourier-basis-of-the-circle/orthonormal.md): with $T=2\pi$, $e_n(x)=e^{inx}$.
- [Fourier Hilbert basis on a circle](../fourier-basis-of-the-circle/basis.md): with $T=2\pi$.
- [Complex sine on the real axis](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/identities-for-complex-sine-and-cosine/complex-sine-on-the-real-axis.md) and [Complex cosine on the real axis](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/identities-for-complex-sine-and-cosine/complex-cosine-on-the-real-axis.md): $\cos(nx)=(e_n+e_{-n})/2$ and $\sin(nx)=(e_n-e_{-n})/(2i)$ at real $x$.
- [Expansion in a Hilbert basis](../../../hilbert-spaces/orthogonal-systems-and-general-orthogonal-series/hilbert-basis-expansion.md): for the stated expansion.
- [Coordinates in the circle Fourier basis](../fourier-basis-of-the-circle/coordinates.md): the complex coordinates of $g$ are its Fourier coefficients.
- [A complete subspace has an orthogonal projection](../../../hilbert-spaces/of-complete-space.md): if the closed real span were proper, a nonzero vector orthogonal to it would exist.
- An orthonormal family with dense span is a Hilbert basis (plain text).

## Expansion

- Formalize the real trigonometric orthonormal basis of the circle.

## Sources

- The result is derived here.
