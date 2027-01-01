# Quadratic normal form of a smooth real hypersurface

Let $M\subset\mathbb C^n$ be a smooth real hypersurface and $p\in M$. There are local biholomorphic coordinates $(z,w)\in\mathbb C^{n-1}\times\mathbb C$ carrying $p$ to $0$ in which $M$ has equation

$$\operatorname{Im}w=\sum_{j=1}^{a}|z_j|^2-\sum_{j=a+1}^{a+b}|z_j|^2+E(z,\bar z,\operatorname{Re}w).$$

The smooth real remainder and all of its derivatives of orders one and two vanish at $0$. If $M$ bounds an open set, choose the coordinates with the interior on the side where $\operatorname{Im}w$ exceeds the right-hand side. Then $a,b$ count the positive and negative eigenvalues of the Levi form on the complex tangent space, respectively, and $a+b\le n-1$. A null Levi direction contributes no quadratic term; its higher-order terms are not being discarded from the hypersurface.

## Depends on

- [Levi form on the complex tangent of an oriented boundary](../levi-form-on-a-boundary/oriented-boundary-levi-form.md)
- [Is Local Defining Function](../../../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/sets-with-smooth-boundary-in-boundaryless-manifo/is-local-defining-function.md): use a smooth real defining function with nonzero differential.
- [Complex Hessian](../complex-hessian.md): for this side use a defining function $r<0$ inside. The Levi form is its Hermitian Hessian restricted to $\sum_j r_{z_j}(p)v_j=0$; Lebl uses entries $r_{\bar z_j z_k}$, the transpose of the indexed entries on the linked page.
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [A smooth real hypersurface as a graph over its tangent plane](a-real-hypersurface-as-a-graph-over-its-tangent-plane.md), for the first coordinates, with the interior on the side of larger $\operatorname{Im}w$ (Proposition 2.3.3, pp. 65–66)
- [A local biholomorphism preserving the interior preserves Levi inertia](../levi-form-on-a-boundary/boundary-biholomorphism-preserves-inertia.md)
- [Two holomorphic corrections to the normal coordinate of a hypersurface](../../regularity-of-holomorphic-functions-of-several-v/two-holomorphic-corrections-to-the-normal-coordinate-of-a-hypersurface.md)
- [Implicit function theorem](../../../../real-functions/multivariable-calculus/inverse-and-implicit-functions/implicit-function-theorem.md): after translating and aligning the real normal with the imaginary normal coordinate, solve the defining equation as a graph with zero linear part. Reapply the implicit function theorem after correcting the normal coordinate.
- [Taylor's theorem with little-o remainder in several variables](../../../../real-functions/multivariable-calculus/taylor-expansions-and-second-derivatives/taylor-is-little-o-multivariable.md): supplies the second-order Taylor expansion of the smooth graph.
- [Spectral theorem for normal matrices](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/spectral-theorem-for-normal-matrices/exists-unitary-diagonal-of-is-star-norma.md): a unitary tangential change diagonalizes the remaining Hermitian matrix. Its diagonal is real; rescaling each nonzero eigendirection gives coefficients $+1$ and $-1$ according to sign, while kernel directions retain coefficient zero.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §2.3, Lemma 2.3.9 and proof, pp. 73–74; Proposition 2.3.3, pp. 65–66, for the initial graph; Definition 2.3.5, pp. 66–67 for the oriented Levi form. Pinned Mathlib gives [unitary diagonalization of a Hermitian matrix](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Matrix/Spectrum.lean#L143 "Matrix.IsHermitian.spectral_theorem").
