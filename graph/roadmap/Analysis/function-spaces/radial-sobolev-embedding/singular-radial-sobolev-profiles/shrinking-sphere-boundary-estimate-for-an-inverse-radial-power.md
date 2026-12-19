# Shrinking-sphere boundary estimate for an inverse radial power

**Lemma (Kinnunen, §1.2, Example 1.10, estimate following (1.11), pp. 6–7).** Let $n\ge2$, $B=\{x\in\mathbb R^n:\lVert x\rVert<1\}$, and $0<\alpha<n-1$. Let $\varphi$ be a real smooth function compactly supported in $B$, with supremum norm $\lVert\varphi\rVert_\infty$ on $B$. For $0<\varepsilon<1$, write $S_\varepsilon=\{x:\lVert x\rVert=\varepsilon\}$ and let $\nu(x)=-x/\varepsilon$ on $S_\varepsilon$, the outward unit normal of the annulus $\varepsilon<\lVert x\rVert<1$ there. For every coordinate $j\in\{1,\ldots,n\}$,

$$
\left|\int_{S_\varepsilon}\lVert x\rVert^{-\alpha}\varphi(x)\nu_j(x)\,dS(x)\right|
\le \omega_{n-1}\lVert\varphi\rVert_\infty\,\varepsilon^{n-1-\alpha},
$$

where $dS$ is surface measure and $\omega_{n-1}$ is the surface area of the unit sphere in $\mathbb R^n$. In particular, the boundary integral tends to zero as $\varepsilon\downarrow0$.

**Proof.** On $S_\varepsilon$ the inverse power is $\varepsilon^{-\alpha}$ and $|\nu_j|\le1$. The surface area of $S_\varepsilon$ is $\omega_{n-1}\varepsilon^{n-1}$. Multiplying these bounds gives the estimate, and $n-1-\alpha>0$ makes its right-hand side tend to zero.

## Depends on

- [Real $n$-space with the Euclidean norm](../rn.md)
- [Real power of a real number](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md)
- [Smooth test functions](../../../partial-differential-equations/p-lya-s-conjecture-on-laplacian-eigenvalues/smooth-test-space.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Sources

- Juha Kinnunen, *Sobolev Spaces*, Aalto University, 2026, [§1.2, Example 1.10, boundary estimate immediately after (1.11), pp. 6–7](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=9).
