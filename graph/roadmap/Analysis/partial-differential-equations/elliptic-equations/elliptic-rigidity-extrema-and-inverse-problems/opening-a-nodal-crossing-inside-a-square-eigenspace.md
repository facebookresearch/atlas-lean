# Opening a nodal crossing inside a square eigenspace

On the open square $(0,\pi)^2$, let $u_{pq}(x,y)=\sin(px)\sin(qy)$ for positive integers $p,q$. The two Dirichlet eigenfunctions $u_{31}$ and $u_{13}$ of $-\Delta$ have the same eigenvalue $10$. Two combinations in this eigenspace illustrate how the interior nodal set (the points where the eigenfunction vanishes) changes:

- For $u_{31}-u_{13}$ the interior nodal set is the union of the two open diagonals $y=x$ and $y=\pi-x$, which meet only at the center $(\pi/2,\pi/2)$.
- For $u_{31}-\tfrac13u_{13}$ the interior nodal set is $\{(x,y)\in(0,\pi)^2:\cos^2x=\tfrac13\cos^2y+\tfrac16\}$. It is the union of the graphs $x=g(y)$ and $x=\pi-g(y)$ for $0<y<\pi$, where $g(y)=\arccos\sqrt{\cos^2y/3+1/6}$ is continuous with values in $(\pi/4,\arccos(1/\sqrt6)]$, a subset of $(\pi/4,\pi/2)$. So this set has exactly two connected components, one in $x<\pi/2$ and one in $x>\pi/2$, and it does not contain the center: the crossing has opened.

The eigenfunction changes, not the domain, boundary condition or eigenvalue. The sides of the square, where both combinations vanish by the Dirichlet condition, are not counted as interior nodal lines.

## Depends on

- [Laplacian on a vector space as a sum of second directional derivatives](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md): on the Euclidean square the Laplacian is the sum of the two unmixed second coordinate derivatives.
- [Dirichlet spectrum of an open set](../../p-lya-s-conjecture-on-laplacian-eigenvalues/is-dirichlet-spectrum.md): the boundary condition is zero value on all four edges; the eigenvalue here is obtained from the displayed sine products.

## Proof depends on

- [Second derivative of a Dirichlet sine eigenfunction](../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/dirichlet-sine-iterated-deriv-two.md): after rescaling the coordinate to $(0,\pi)$, each separated product has eigenvalue $p^2+q^2$. For the nodal calculation divide $u_{31}-a u_{13}$ by the positive factor $\sin x\sin y$. The triple-angle identity gives $4\cos^2x-1-a(4\cos^2y-1)$. At $a=1$ this vanishes exactly on the diagonals. At $a=1/3$ one has $\cos^2x=\cos^2y/3+1/6$, strictly between zero and one. For every $y$ this gives two disjoint continuous choices of $x$, by strict monotonicity of cosine on $(0,\pi)$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=383), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §13.3, Example 13.3.1(c), (13.3.1), p. 373 and [Figure 13.5(d)–(e), p. 374](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=384). The text describes the opening of the crossing and the figure names the two combinations. The trigonometric calculation verifies the pictured interior nodal sets.
- Pinned mathlib4: [`Real.sin_three_mul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Trigonometric.lean#L745), [`Real.sin_pos_of_pos_of_lt_pi`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Basic.lean#L411) and [`Real.strictAntiOn_cos`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Basic.lean#L592), for the trigonometric steps only.
