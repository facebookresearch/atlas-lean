# Convergence of annular volume terms for an inverse radial power

**Lemma (Kinnunen, §1.2, Example 1.10, limit of (1.11), p. 7).** Let $n\ge2$, $B=\{x\in\mathbb R^n:\lVert x\rVert<1\}$, and $0<\alpha<n-1$. Set $u(x)=\lVert x\rVert^{-\alpha}$ and $G(x)=-\alpha x/\lVert x\rVert^{\alpha+2}$ for $x\ne0$, with arbitrary values at the origin. For a real smooth function $\varphi$ compactly supported in $B$, a coordinate $j\in\{1,\ldots,n\}$, and $A_\varepsilon=\{x:\varepsilon<\lVert x\rVert<1\}$ with $0<\varepsilon<1$, the two Lebesgue integrals converge as follows:

$$
\left(\int_{A_\varepsilon}u\,\partial_j\varphi\,dx,\ \int_{A_\varepsilon}G_j\varphi\,dx\right)
\longrightarrow
\left(\int_B u\,\partial_j\varphi\,dx,\ \int_B G_j\varphi\,dx\right)
\qquad\text{as }\varepsilon\downarrow0.
$$

**Proof.** The indicators of $A_\varepsilon$ converge to $1$ almost everywhere in $B$. The restricted integrands are bounded in absolute value by $|u|\lVert\nabla\varphi\rVert_\infty$ and $\lVert G\rVert\lVert\varphi\rVert_\infty$, respectively, with supremum norms taken on $B$. Since $\alpha<n$, polar coordinates give $\int_B |u|\,dx=\omega_{n-1}\int_0^1 r^{n-\alpha-1}\,dr=\omega_{n-1}/(n-\alpha)<\infty$, where $\omega_{n-1}$ is the surface area of the unit sphere in $\mathbb R^n$. The classical gradient has integrable norm by the radial integral bound. Thus dominated convergence applies to each integral.

## Depends on

- [Real $n$-space with the Euclidean norm](../rn.md)
- [Real power of a real number](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md)
- [Smooth test functions](../../../partial-differential-equations/p-lya-s-conjecture-on-laplacian-eigenvalues/smooth-test-space.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Radial integral of the classical gradient of an inverse power](radial-integral-of-the-classical-gradient-of-an-inverse-power.md)
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Sources

- Juha Kinnunen, *Sobolev Spaces*, Aalto University, 2026, [§1.2, Example 1.10, dominated-convergence argument for (1.11) and the subsequent integrability criterion, p. 7](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=10).
