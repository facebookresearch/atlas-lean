# Smooth monoids, rings and actions

Let $\mathbb{k}$ be a nontrivially normed field, $E$ a normed space over $\mathbb{k}$, $I$ a model with corners on $E$ with model space $H$, and $n$ a smoothness exponent: a natural number, $\infty$, or $\omega$ (analytic). A $C^n$ manifold $G$ modelled on $I$ has $C^n$ multiplication when its multiplication $G\times G\to G$ is $C^n$; with an associative multiplication with unit this is a $C^n$ monoid. A $C^n$ semiring (in particular a $C^n$ ring) is a semiring that is a $C^n$ manifold modelled on $I$ on which both addition and multiplication are $C^n$. An action $G\times M\to M$ of a space $G$ with charts modelled on $I$ on a space $M$ with charts modelled on a model with corners $I'$ over the same field is $C^n$ when the action map is $C^n$; this condition includes no manifold condition on $G$ or $M$.

## Idea

These are the pieces of a Lie group taken one at a time. Dropping inversion from a Lie group leaves a manifold with smooth multiplication, such as the square matrices $M_n(\mathbb{R})$ under matrix multiplication, a monoid that is not a group. Adding a smooth addition gives a smooth ring: $M_n(\mathbb{R})$ again, or any finite-dimensional real algebra. A smooth action is how Lie groups act on manifolds: $GL_n(\mathbb{R})$ acting on $\mathbb{R}^n$ by matrix multiplication, or the rotation group acting on the sphere. Keeping the conditions separate lets one state results with exactly the smoothness they use.

## Statements

- [Smooth multiplication on a manifold](smooth-multiplication-on-a-manifold.md) — the main notion: a $C^n$ manifold whose multiplication is $C^n$.
- [Smooth action on a manifold](smooth-action-on-a-manifold.md) — a jointly $C^n$ action map.
- [Smooth semiring](smooth-semiring.md) — smooth addition and multiplication together; it covers smooth rings.

## Sources

- Mathlib, [`Mathlib/Geometry/Manifold/Algebra/Monoid.lean`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Algebra/Monoid.lean#L66 "ContMDiffMul").
- Mathlib, [`Mathlib/Geometry/Manifold/Algebra/SMul.lean`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Algebra/SMul.lean#L68 "ContMDiffSMul").
- Mathlib, [`Mathlib/Geometry/Manifold/Algebra/Structures.lean`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Algebra/Structures.lean#L30 "ContMDiffRing").
