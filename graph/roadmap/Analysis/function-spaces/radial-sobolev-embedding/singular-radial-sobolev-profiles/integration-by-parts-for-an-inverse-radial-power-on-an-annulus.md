# Integration by parts for an inverse radial power on an annulus

**Lemma (Kinnunen, §1.2, Example 1.10, (1.11), p. 6).** Let $n\ge 2$, $B=\{x\in\mathbb R^n:\lVert x\rVert<1\}$, $\alpha>0$, and $0<\varepsilon<1$. Put $A_\varepsilon=\{x:\varepsilon<\lVert x\rVert<1\}$ and $S_\varepsilon=\{x:\lVert x\rVert=\varepsilon\}$. For $x\ne 0$ set $u(x)=\lVert x\rVert^{-\alpha}$ and $G_j(x)=-\alpha x_j/\lVert x\rVert^{\alpha+2}$, where $j\in\{1,\ldots,n\}$. If $\varphi$ is a real smooth function compactly supported in $B$, then

$$
\int_{A_\varepsilon}u\,\partial_j\varphi\,dx
=-\int_{A_\varepsilon}G_j\varphi\,dx
+\int_{S_\varepsilon}u\varphi\nu_j\,dS,
$$

where $\nu(x)=-x/\varepsilon$ is the outward unit normal of the annulus on its inner sphere, $dx$ is Lebesgue measure, and $dS$ is surface measure.

**Proof.** Away from the origin the classical derivative $\partial_j u$ equals $G_j$. Apply the divergence theorem to the vector field $u\varphi e_j$ on the annulus, where $e_j$ is the $j$th coordinate unit vector. The outer boundary contributes nothing because $\varphi$ vanishes near it. The product rule gives $\partial_j(u\varphi)=G_j\varphi+u\partial_j\varphi$; rearranging yields the identity.

## Depends on

- [Real $n$-space with the Euclidean norm](../rn.md)
- [Real power of a real number](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md)
- [Smooth test functions](../../../partial-differential-equations/p-lya-s-conjecture-on-laplacian-eigenvalues/smooth-test-space.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Fréchet derivative of the norm at a nonzero point](../../../hilbert-spaces/derivatives-of-the-norm/has-fderiv-at-norm.md)

## Sources

- Juha Kinnunen, *Sobolev Spaces*, Aalto University, 2026, [§1.2, Example 1.10, equation (1.11), p. 6](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=9).
