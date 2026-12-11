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

- [Local smooth approximation of Sobolev functions by mollification](../../sobolev-spaces-and-variational-foundations/friedrichs-mollifier-sobolev-approximation.md): smooth approximants differentiate by mollifying the weak gradient; the proof uses the uniform gradient bound, not norm density at the infinity endpoint.
- [Mazur's lemma, explicit finite convex combinations](../../../banach-spaces/duality-and-weak-topologies/mazur-s-lemma/exists-finite-convex-combination-norm-su.md): finite convex combinations of weakly convergent difference quotients recover a norm limit with the same coordinate bounds.

## Expansion

Supply the continuous representative and uniform mollified gradient bound, and the identification of the local weak limits of difference quotients, in the proof of Theorem 3.31 (pp. 79–81).

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§3.4, Theorem 3.31 and proof, pp. 79–81](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=82).
