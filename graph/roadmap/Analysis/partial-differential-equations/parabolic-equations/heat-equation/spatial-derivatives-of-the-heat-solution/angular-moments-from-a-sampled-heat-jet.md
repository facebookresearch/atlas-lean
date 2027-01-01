# Angular moments from a sampled heat jet

Let $\mu$ be a finite nonnegative Borel measure on $\mathbb R^d$, $d\ge1$. Use its free heat evolution with diffusivity one, $u(x,t)=\int(4\pi t)^{-d/2}e^{-|x-y|^2/(4t)}\,d\mu(y)$ for $t>0$. At the origin observe its value $u_n$, spatial gradient $g_n$ and spatial Hessian $H_n$ at the known times

$$t_n=\frac{1}{4(s_0+nh)},\qquad s_0,h>0,\quad n=0,1,\ldots.$$

No support bound or finite spatial moment of $\mu$ is assumed. The data determine the radial mass law and the first two conditional position moments on almost every sphere, but in general not the conditional distribution on that sphere. The following test describes the exact range, including which records determine the source uniquely.

**Range test.** For candidate real values, real $d$-vectors and real symmetric $d$-by-$d$ Hessians form the symmetric matrices

$$B_n=(4\pi t_n)^{d/2}\begin{pmatrix}u_n&2t_ng_n^{\mathsf T}\\2t_ng_n&4t_n^2 H_n+2t_n u_n I_d\end{pmatrix}.$$

1. For every $k,n\ge0$ require $\sum_{j=0}^{k}(-1)^j\binom{k}{j}B_{n+j}\succeq0$. Then there is exactly one finite symmetric matrix measure $M$ on $[0,1]$ with $M(E)\succeq0$ for every Borel set $E$ and $B_n=\int z^n\,dM(z)$.
2. Require $M(\{0\})=0$. Put $\alpha=M_{00}$ (index zero denotes the first row and column) and $r(z)=\sqrt{-\log(z)/h}$ for $0<z\le1$. Require $\int_{(0,1]} z^{-s_0/h}\,d\alpha(z)<\infty$.
3. On $(0,1]$ require the **measure identity** $\sum_{i=1}^d M_{ii}=r^2\alpha$, not just equality of total masses.

These three tests are necessary and sufficient. The mass of the source is the integral in test 2; its distribution under $y\mapsto|y|$ is the pushforward of $z^{-s_0/h}\alpha(dz)$ by $r$. In particular the possible atom at the physical origin is read at $z=1$; $z=0$ is not a physical radius.

**All sources and uniqueness.** Write the matrix density relative to $\alpha$ as

$$D(z)=\frac{dM}{d\alpha}(z)=\begin{pmatrix}1&m(z)^{\mathsf T}\\ m(z)&Q(z)\end{pmatrix}.$$

On the sphere of radius $r(z)$, the allowed conditional laws are precisely the probabilities with mean $m(z)$ and raw second moment $Q(z)$. For positive radius the corresponding moments of the unit direction are $m/r$ and $Q/r^2$. All source measures result from integrating such probability kernels against $z^{-s_0/h}\alpha(dz)$. The least possible number of support points in the conditional law is **exactly $\operatorname{rank}D(z)$**, attained by one Borel choice across radii. The source is unique if and only if $\operatorname{rank}D\le2$ for $\alpha$-almost every $z$. The zero record gives only the zero measure. All shell statements about a given measure are up to radial null sets.

## Depends on

- [Fundamental solution of the heat equation](../heat-kernel.md)
- [Radon–Nikodym theorem for finite signed measures](../../../../../MeasureTheory/signed-vector-measures/absolute-continuity-and-decomposition-of-vector/radon-nikodym-theorem-for-signed-measures/with-density-rn-deriv-eq.md)
- [Existence of regular conditional distributions (kernel form)](../../../../../Probability/foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/exists-regular-conditional-distribution.md)

## Proof depends on

- [The heat jet of a finite measure at the origin](heat-jet-of-a-finite-measure-at-the-origin.md), for the matrices $B_n$ as moments
- [An orthonormal basis with zero diagonal for a traceless symmetric matrix](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/orthonormal-basis-with-zero-diagonal-for-a-traceless-matrix.md), for the realization on a sphere
- [Hausdorff positivity criterion](../../../../harmonic-analysis/integral-transforms/hausdorff-moment-problem/hausdorff-positivity.md)
- [Hausdorff moment determinacy on [0, 1]](../../../../harmonic-analysis/integral-transforms/moment-problem-for-compactly-supported-measures/measure-eq-of-forall-integral-pow-eq.md)
- [Spectral Pseudo Inverse](../../../../operator-theory/spectral-theory/hermitian-matrices-and-singular-values/spectral-pseudo-inverse.md)
- [Characteristic functions determine finite measures](../../../../../Probability/characteristic-functions/characteristic-functions-of-finite-measures/inversion-formula/char-fun-determines-finite-measures.md)

## Expansion

A good expansion links these prerequisites:

- The value, gradient and Hessian at the origin of the heat evolution of a finite measure, by differentiation under the integral sign; [it has a page](heat-jet-of-a-finite-measure-at-the-origin.md).
- The matrix Hausdorff moment theorem on $[0,1]$: the matrix difference test gives exactly one finite matrix measure with $M(E)\succeq0$ and the given moments.
- Absolute continuity of a positive semidefinite matrix measure with respect to a measure that dominates its diagonal entries.
- Uniqueness of disintegrations: two probability kernels that integrate to the same measure agree almost everywhere.
- Realization on a sphere: a positive semidefinite $D$ with $D_{00}=1$ and $\operatorname{tr}Q=r^2$ is the moment matrix of a law on the sphere of radius $r$ with $\operatorname{rank}D$ atoms, and of no law with fewer support points.
- An orthonormal basis with zero diagonal for a traceless real symmetric matrix; [it has a page](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/orthonormal-basis-with-zero-diagonal-for-a-traceless-matrix.md).
- Uniqueness of that law when $\operatorname{rank}D\le2$, and a second law when $\operatorname{rank}D\ge3$.
- The Kuratowski–Ryll-Nardzewski measurable selection theorem, for Borel choices across radii.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=121), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §3.2.4, (3.2.20)–(3.2.24), printed pp. 111–112, for the forward Gaussian convolution and whole-space kernel.

The main result is derived here.
