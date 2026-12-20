# Convergence of widening and narrowing

On a pointed ω-complete partial order, guarded iteration of an ω-continuous transfer function with a widening stabilizes above the least fixed point at a state that contains its own image.

## Idea

A loop can generate an infinite ascending chain of approximations even when each step is computable. Widening can jump past many steps to reach an inductive bound. Narrowing may then recover precision without losing the upper bound; neither procedure promises the exact least fixed point. For [interval analysis with widening and narrowing](interval-analysis-termination-and-soundness.md), the upward iteration is unguarded and the widening stabilizes on arbitrary inputs.

## Statements

- [Guarded widening iteration reaches a sound bound](upward.md)
- [Widening operator on a partial order](operators.md)
- [Narrowing operator on a partial order](narrowing.md)
- [Narrowing improves a bound while retaining inductiveness](downward.md)
- [Widening for arbitrary input sequences](arbitrary-input-widening.md)
- [Unguarded widening reaches a pre-fixed point](unguarded-widening.md)
- [Narrowing on ordered pairs of bounds](narrowing-on-ordered-pairs.md)
- [Narrowing on nested integer intervals](interval-narrowing.md)
- [Interval narrowing precludes an infinite strict descent](interval-narrowing-descent.md)
- [Narrowing from a pre-fixed point of a monotone map](narrowing-from-a-prefixed-point.md)
- [Termination and soundness of interval analysis with widening and narrowing](interval-analysis-termination-and-soundness.md)
