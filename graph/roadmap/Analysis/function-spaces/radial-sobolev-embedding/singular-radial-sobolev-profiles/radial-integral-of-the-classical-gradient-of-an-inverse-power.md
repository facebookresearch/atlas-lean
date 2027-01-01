# Radial integral of the classical gradient of an inverse power

**Lemma (Kinnunen, §1.2, Example 1.10, p. 7).** Let $n\ge2$, $B=\{x\in\mathbb R^n:\lVert x\rVert<1\}$, and $0<\alpha<n-1$. For $x\ne0$ define $G(x)=-\alpha x/\lVert x\rVert^{\alpha+2}$, with any value at the origin. Let $\omega_{n-1}$ be the surface area of the unit sphere in $\mathbb R^n$. Then for every coordinate $j\in\{1,\ldots,n\}$,

$$
\int_B |G_j(x)|\,dx\le \int_B\lVert G(x)\rVert\,dx
=\frac{\alpha\omega_{n-1}}{n-1-\alpha}<\infty,
$$

where $dx$ is Lebesgue measure.

**Proof.** Each coordinate is bounded in absolute value by the Euclidean norm. Away from zero, $\lVert G(x)\rVert=\alpha\lVert x\rVert^{-\alpha-1}$. Integrating in polar coordinates gives

$$
\int_B\lVert G(x)\rVert\,dx
=\alpha\omega_{n-1}\int_0^1 r^{n-\alpha-2}\,dr
=\frac{\alpha\omega_{n-1}}{n-1-\alpha}.
$$

The radial integral converges at zero because $n-\alpha-2>-1$.

## Depends on

- [Real $n$-space with the Euclidean norm](../rn.md)
- [Real power of a real number](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Sources

- Juha Kinnunen, *Sobolev Spaces*, Aalto University, 2026, [§1.2, Example 1.10, radial computation after the boundary estimate, p. 7](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=10).
