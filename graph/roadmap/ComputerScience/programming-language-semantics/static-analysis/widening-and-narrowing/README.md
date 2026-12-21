# Convergence of widening and narrowing

On a pointed ω-complete partial order, guarded iteration of an ω-continuous transfer function with a widening stabilizes above the least fixed point at a state that contains its own image.

## Idea

A loop can generate an infinite ascending chain of approximations even when each step is computable. Widening can jump past many steps to reach an inductive bound. Narrowing may then recover precision without losing the upper bound; neither procedure promises the exact least fixed point. The [interval analysis](../interval-analysis-with-widening-and-narrowing.md) uses an unguarded upward iteration and a widening that stabilizes on arbitrary input sequences.

## Statements

- [Guarded widening iteration reaches a sound bound](upward.md)
- [Widening operator on a partial order](operators.md)
- [Narrowing operator on a partial order](narrowing.md)
- [Narrowing improves a bound while retaining inductiveness](downward.md)
