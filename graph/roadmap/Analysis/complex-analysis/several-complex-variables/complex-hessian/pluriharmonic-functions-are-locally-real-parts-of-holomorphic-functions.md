# Pluriharmonic functions are locally real parts of holomorphic functions

Let $U\subseteq\mathbb C^n$ be open and let $u:U\to\mathbb R$ be of class $C^2$. The following are equivalent:

- On each affine complex line, the restriction of $u$ is harmonic wherever that line lies in $U$; that is, $u$ is pluriharmonic.
- Every $p\in U$ has an open neighborhood $V\subseteq U$ on which $u=\operatorname{Re}F$ for some holomorphic $F:V\to\mathbb C$.

One can equivalently ask for $u$ to be the imaginary part of a local holomorphic function. The neighborhood and the function can depend on $p$.

## Depends on

- [Is Harmonic On](../../../potential-theory/uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md): the function of one variable $t\mapsto u(a+tb)$ is tested on the open set of parameters for which $a+tb\in U$.
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): the differentiability assumption on the real-valued function is of order two over the real scalars.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): holomorphy of the local representative means differentiability over the complex scalars.

## Proof depends on

- [Harmonicity of the real and imaginary parts of a holomorphic function](../../../potential-theory/harmonic-functions-in-the-plane/harmonicity-of-real-and-imaginary-parts.md): restrict a local holomorphic representative to a complex line. Its real and imaginary parts are harmonic there.
- [Harmonic functions are smooth](../../../potential-theory/regularity-of-harmonic-functions/harmonic-functions-are-smooth.md): in the converse direction, adding the Laplace equations from the coordinate lines gives the real Laplace equation. Hence the initially twice differentiable function is smooth.
- [Symmetry of the Hessian](../../../real-functions/multivariable-calculus/taylor-expansions-and-second-derivatives/hessian-matrix/hessian-matrix-symmetric.md): write $Jv=iv$ and $B=D^2u$. Harmonicity on every line gives $B(v,v)+B(Jv,Jv)=0$. Polarizing this identity and using symmetry gives $B(v,Jw)=B(w,Jv)$, so the real one-form $-du\circ J$ is closed.
- [Local primitives of closed forms](../../../../Geometry/differential-geometry/differentiable-manifolds/differential-forms-and-integration/local-primitives-of-closed-forms.md): take a local primitive $h$ of $-du\circ J$. Then $d(u+ih)$ is complex-linear, so $u+ih$ is the desired holomorphic representative. Multiplication by $i$ exchanges a real part with an imaginary part.

## Related topics

- [Existence of a holomorphic function with prescribed harmonic real part](../../../potential-theory/exists-analytic-on-nhd-re-eq-of-is-simpl.md): in one complex variable a harmonic function on a simply connected open set has a single holomorphic representative of its real part on that entire set. Here the assertion is local, in arbitrary finite dimension.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=84), v4.5 (December 9, 2026), §2.4, [Definition 2.4.8, p. 83](https://www.jirka.org/scv/scv.pdf#page=83), and the prose immediately before Exercise 2.4.18, p. 84, which states the equivalence. Its proof is posed as an exercise in Exercise 2.4.20, p. 84; the local-primitive argument above verifies the converse direction independently.
- Pinned Mathlib: [a real derivative which is the restriction of a complex-linear map is also a complex derivative](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/FDeriv/RestrictScalars.lean#L87-L90).
