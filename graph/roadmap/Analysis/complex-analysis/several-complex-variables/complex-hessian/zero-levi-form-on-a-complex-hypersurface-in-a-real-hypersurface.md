# Vanishing of the Levi form along a contained complex hypersurface

Suppose that a smooth real hypersurface $M\subseteq\mathbb C^n$ contains a smooth complex hypersurface $X$: near each of its points, $X$ is the zero set of a holomorphic function with nonzero differential. At every $p\in X$ the Levi form of $M$ is identically zero on its complex tangent space $T^{1,0}_pM$. The conclusion concerns the points of $X$, not necessarily the rest of $M$.

## Depends on

- [Is Local Defining Function](../../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/sets-with-smooth-boundary-in-boundaryless-manifo/is-local-defining-function.md): a smooth real defining function for either local side of $M$ has nonzero differential on the hypersurface.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): the nonzero differential defining $X$ is taken over the complex scalars.
- [Complex Hessian](complex-hessian.md): for a real local defining function $r$ of $M$, its Levi form is the mixed complex Hessian restricted to vectors satisfying $\sum_j r_{z_j}(p)v_j=0$.
- [Levi form on the complex tangent of an oriented boundary](levi-form-on-a-boundary/oriented-boundary-levi-form.md): choose either local side and use a defining function negative on it. In the Hermitian matrix for this convention the barred derivative indexes the row.

## Proof depends on

- [Holomorphic functions of several variables are smooth](../regularity-of-holomorphic-functions-of-several-v/cont-diff-on-infty-of-differentiable-on.md): the local defining function of $X$ has the regularity required by the complex submersion theorem.
- [Surjective differential gives a submersion between finite-dimensional manifolds](../../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/submersions/submersion-at-of-surjective-mfderiv.md): apply this over $\mathbb C$ to a local holomorphic defining function for $X$. Its nonzero complex-linear differential onto a one-dimensional target is surjective. In holomorphic submersion charts centered at the point and its image, the zero fiber is $w=0$.
- [Implicit function theorem](../../../real-functions/multivariable-calculus/inverse-and-implicit-functions/implicit-function-theorem.md): after rotating $w$ so that $T_0M=\{\operatorname{Im}w=0\}$, a real defining function has nonzero derivative in the $\operatorname{Im}w$ direction. Solving for this coordinate gives the smooth graph $\operatorname{Im}w=\rho(z,\bar z,\operatorname{Re}w)$ with $d\rho(0)=0$.
- [Real Hessian](real-hessian.md): containment gives $\rho(z,\bar z,0)=0$. In the resulting defining equation the pure tangential second derivatives in the real and imaginary $z$-coordinates vanish at the origin, hence so do all mixed complex tangential entries.
- [Constant functions have zero complex Hessian](complex-hessian-const.md): apply in the $z$ variables to the zero function obtained by setting $w=0$, not to the ambient defining function.
- [Holomorphic maps preserve the two hypersurface tangent types](holomorphic-maps-preserve-hypersurface-tangent-types.md): identify $T^{1,0}_pM$ with the tangential $z$ directions in the adapted coordinates.
- [Complex Hessian of a defining function under a biholomorphic change](levi-form-on-a-boundary/complex-hessian-pullback.md): use the mixed Hessian congruence for the pulled-back defining function, restricted to those tangent spaces.
- [A local biholomorphism preserving the interior preserves Levi inertia](levi-form-on-a-boundary/boundary-biholomorphism-preserves-inertia.md): carry the chosen side to its image and compare the numbers of positive, negative and zero eigenvalues of the restricted forms.
- [Spectral theorem for normal matrices](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/spectral-theorem-for-normal-matrices/exists-unitary-diagonal-of-is-star-norma.md): diagonalize the restricted Hermitian matrix to recognize the zero form from its all-zero spectrum.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=197), v4.5 (December 9, 2026), §6.8, Example 6.8.1, printed p. 197, including the adapted coordinates and divisibility of the graphing function by the real part of the last coordinate. For straightening see [Theorem 1.3.8, p. 32](https://www.jirka.org/scv/scv.pdf#page=32); for the tangent isomorphism and graph coordinates see [§2.3, Propositions 2.3.2–2.3.3, pp. 65–66](https://www.jirka.org/scv/scv.pdf#page=65).
- Lebl, same edition, §2.3, [Definition 2.3.5 and the following description of the Levi form, p. 66](https://www.jirka.org/scv/scv.pdf#page=66), [the inertia convention and Proposition 2.3.6, p. 68](https://www.jirka.org/scv/scv.pdf#page=68), and [the mixed derivative computation and Theorem 2.3.8, pp. 71–72](https://www.jirka.org/scv/scv.pdf#page=71) for transport under a biholomorphism preserving the chosen sides.
- Mathlib, [`Filter.EventuallyEq.fderiv_eq` and `Filter.EventuallyEq.fderiv`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/FDeriv/Congr.lean#L258-L262) for locality when differentiating the zero restriction twice.
- Mathlib, [`Matrix.IsHermitian.spectral_theorem`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Matrix/Spectrum.lean#L143-L146) for unitary diagonalization of a Hermitian matrix.
