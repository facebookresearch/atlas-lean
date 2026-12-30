# Mixed Levi signature gives extension to a full neighborhood

Let $M\subseteq\mathbb C^n$ be a smooth real hypersurface and suppose its Levi form at $p\in M$ has both a positive and a negative eigenvalue. On some neighborhood $V$ of $p$, every smooth CR function on $M$ is the restriction of a function holomorphic throughout $V$. Here both signs refer to the complex tangential form for the same real defining function; the condition is unchanged if the sides are exchanged.

## Depends on

- [Is Local Defining Function](../../../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/sets-with-smooth-boundary-in-boundaryless-manifo/is-local-defining-function.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Bar Deriv Along](../../wirtinger-derivatives-and-the-cauchy-green-trans/bar-deriv-along.md): for hypersurface data use the tangential differential: $d_Mf(X)+i\,d_Mf(iX)=0$ whenever both real vectors $X,iX$ are tangent. The linked ambient formula describes these directions in local coordinates; no extension of $f$ is assumed.
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Complex Hessian](../../complex-hessian/complex-hessian.md): use the Hermitian matrix $(r_{\bar z_j z_k})$ on the complex tangent space; this transposes the linked Hessian convention.

## Proof depends on

- [One-sided Lewy extension of smooth CR data](one-sided-extension-by-levi-sign.md): choose a one-sided holomorphic extension first. On that side there is still a negative tangential direction for its oriented defining function; the interior extension principle carries the holomorphic function through the hypersurface. Its trace agrees with the original data by continuity.
- [Holomorphic extension at a boundary point with a negative Levi eigenvalue](holomorphic-extension-at-a-negative-levi-eigenvalue.md): after extending the CR data to $r<0$ using the positive eigenvalue, use the negative eigenvalue for the same defining function $r$ to continue across the boundary.

## Expansion


The tomato can principle supplies continuation from the chosen side to a full neighborhood. The remaining steps are the proof of one-sided Lewy extension with the prescribed continuous trace and the proof of the tomato can principle via the quadratic boundary normal form, extension to the Hartogs figure's hull, and agreement on the interior overlap.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §3.4, Theorem 3.4.1(iii), p. 126 and final argument on p. 127; Theorem 2.3.11, pp. 75–76.
