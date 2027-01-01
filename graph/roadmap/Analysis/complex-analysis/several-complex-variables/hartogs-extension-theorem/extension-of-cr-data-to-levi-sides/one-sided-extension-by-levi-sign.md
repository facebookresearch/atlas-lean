# One-sided Lewy extension of smooth CR data

Let $M\subseteq\mathbb C^n$ be a smooth real hypersurface and $p\in M$. There is an open neighborhood $V$ of $p$, chosen independently of the smooth CR function $f:M\to\mathbb C$, with the following property. Let $r$ be a smooth real defining function for $M$ on $V$, with nonzero differential on $M$, and write $V_\pm=\{x\in V:\pm r(x)>0\}$. If the Levi form of $r$ has a positive eigenvalue on the complex tangent space at $p$, $f$ has a holomorphic extension to $V_-$ continuous on $V_-\cup(M\cap V)$ and agreeing there on $M\cap V$ with $f$. A negative eigenvalue gives the same conclusion on $V_+$ instead. CR means that $df$ annihilates every tangential vector of type $(0,1)$. Replacing $r$ by $-r$ exchanges both signs and sides.

## Depends on

- [Is Local Defining Function](../../../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/sets-with-smooth-boundary-in-boundaryless-manifo/is-local-defining-function.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Bar Deriv Along](../../wirtinger-derivatives-and-the-cauchy-green-trans/bar-deriv-along.md): for hypersurface data use the tangential differential: $d_Mf(X)+i\,d_Mf(iX)=0$ whenever both real vectors $X,iX$ are tangent. The linked ambient formula describes these directions in local coordinates; no extension of $f$ is assumed.
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)
- [Complex Hessian](../../complex-hessian/complex-hessian.md): use the Hermitian matrix with entries $r_{\bar z_j z_k}$ (the transpose of the linked convention), restricted to $\sum_k r_{z_k}v_k=0$.

## Proof depends on

- [A holomorphic map into a strictly convex space is constant if its norm attains a maximum on a connected open set](../../../cauchy-theory/maximum-modulus-principle.md): using one positive square in boundary normal coordinates, take complex line slices on the negative side with their entire relative boundary on the compact approximation patch. Apply the boundary maximum principle to differences of the approximating polynomials on each slice.
- [Weierstrass convergence theorem in several variables](../../locally-uniform-limits-of-holomorphic-functions/differentiable-on-of-tendsto-locally-uni.md): the slice estimates make the approximating polynomials uniformly Cauchy on the negative side; their limit is holomorphic on its interior.
- [Uniform limits of continuous functions are continuous](../../../../../Topology/uniform-spaces/uniform-limit-theorem.md): the same polynomials converge uniformly on the union of the negative side and the boundary patch, since they converge uniformly to $f$ on the compact approximation patch. Their limit is continuous on that union and has trace $f$. Replacing $r$ by $-r$ gives the opposite-sign case.
- [Baouendi–Trèves local approximation by holomorphic polynomials](../../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/local-polynomial-approximation-of-cr-data/local-uniform-polynomial-approximation.md): choose the compact boundary patch before choosing the CR function, then approximate that function uniformly on the patch by holomorphic polynomials.

## Expansion

The Baouendi–Trèves theorem supplies the compact approximation patch independently of the CR data. Construct Levi normal coordinates and show that the relevant complex line slices on the negative side have their entire relative boundary in that patch.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §3.4, Theorem 3.4.1(i)–(ii) and proof, pp. 126–127; Figure 3.4, p. 127; tangential CR condition in Definition 3.2.3, p. 111. Pinned Mathlib gives the [boundary bound for the modulus on bounded open sets](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/AbsMax.lean#L404 "Complex.norm_le_of_forall_mem_frontier_norm_le").
