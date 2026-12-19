# Bounded Lipschitz representatives on Euclidean space

Let $u$ be a real locally Lebesgue-integrable function on $\mathbb R^n$. Then $u\in W^{1,\infty}(\mathbb R^n)$ if and only if there is a bounded function $v:\mathbb R^n\to\mathbb R$ equal to $u$ Lebesgue-almost everywhere such that, for some finite $L\ge0$,

$$
|v(x)-v(y)|\le L|x-y|\qquad\text{for all }x,y\in\mathbb R^n.
$$

Membership in this Sobolev space requires both $u$ and all its first weak partial derivatives to be essentially bounded.

## Depends on

- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../mem-sobolev-wk.md)
- [Weak derivative](../is-weak-deriv.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Euclidean space $\mathbb{R}^n$](../e.md)

## Proof depends on

- [Local smooth approximation of Sobolev functions by mollification](../../sobolev-spaces-and-variational-foundations/friedrichs-mollifier-sobolev-approximation.md): on bounded balls use a finite $p>n$ to identify the classical derivative of the mollification with the mollified weak derivative. This does not use strong approximation in $W^{1,\infty}$.
- [Standard Friedrichs mollifier on Euclidean space](../../sobolev-spaces-and-variational-foundations/standard-mollifier-on-euclidean-space.md): the kernel is nonnegative, has mass one and has shrinking support. Mollification cannot increase the essential supremum of the gradient norm, and for a continuous representative it converges uniformly on compact subsets.
- [Integral of a derivative on an ordered interval](../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): integrate the smooth derivative along the segment between two fixed points, bound by the uniform gradient estimate times the segment length, then pass to the limit on that segment.
- [Completeness of Sobolev spaces on open domains](../../sobolev-spaces-and-variational-foundations/completeness-of-sobolev-spaces-on-domains.md): its weak-subsequence clause with $k=0,p=2$ applies to the coordinate difference quotients on bounded open sets, since their absolute values are bounded by $L$.
- [Mazur's lemma, explicit finite convex combinations](../../../banach-spaces/duality-and-weak-topologies/mazur-s-lemma/exists-finite-convex-combination-norm-su.md): the finite convex combinations still satisfy the pointwise bound $L$. From norm convergence in $L^2$ take an almost-everywhere convergent subsequence, so the weak partial has the same coordinate bound. Exhausting the space by balls gives essential boundedness of all partials; boundedness of the representative supplies the order-zero condition.
- [Local existence of a weak partial derivative](local-existence-of-a-weak-partial-derivative.md): once the difference-quotient limits have been identified as weak partial derivatives on the balls, assemble them into a global weak partial derivative that agrees almost everywhere with the local one on each ball.

## Expansion


The locality lemma assembles the weak partial derivatives on balls into a global weak partial derivative. Attach the local continuous-representative step from Remarks 3.25, p. 77, and the difference-quotient test identity that identifies the weak subsequential limits on the balls (proof of Theorem 2.32(2), p. 53, reused on p. 80).

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§3.4, Theorem 3.31 and proof, pp. 79–81](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=82). See also Lemma 1.18(3), p. 14, Theorem 1.19, p. 17, and Theorem 2.13, p. 40. For extracting the almost-everywhere subsequence after Mazur’s lemma, pinned Mathlib gives [convergence in measure from norm convergence](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/ConvergenceInMeasure.lean#L449-L461) and [an almost-everywhere convergent subsequence](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/ConvergenceInMeasure.lean#L270-L277).
