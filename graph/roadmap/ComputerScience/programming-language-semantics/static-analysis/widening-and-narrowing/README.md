# Convergence of widening and narrowing

On a pointed ω-complete partial order, guarded iteration of an ω-continuous transfer function with a widening stabilizes above the least fixed point at a state that contains its own image.

## Idea

A loop can generate an infinite ascending chain of approximations even when each step is computable. Widening can jump past many steps to reach an inductive bound. Narrowing may then recover precision without losing the upper bound; neither procedure promises the exact least fixed point. For a different stopping rule, see [Unguarded widening reaches a pre-fixed point](../unguarded-widening.md), which assumes stabilization on arbitrary input sequences.

## Statements

- [Guarded widening iteration reaches a sound bound](upward.md)
- [Widening and narrowing operators on a partial order](operators.md)
- [Narrowing improves a bound while retaining inductiveness](downward.md)
