# Monoidal universal stabilization

Let C be presentable symmetric monoidal with tensor preserving colimits separately. Sp(C) has the compatible symmetric monoidal structure with unit σ_C(1_C^⊗), and σ_C is symmetric monoidal. For stable presentable symmetric monoidal D with separately colimit-preserving tensor, restriction gives an equivalence between colimit-preserving symmetric monoidal functors Sp(C)→D and C→D.

## Proof sketch

For every positive arity, curry the operation and apply the full stabilization equivalence pointwise in the other variables. Fun^L(C,D) has U-colimits computed pointwise, and restriction and its inverse preserve them, so this retains separate U-colimit preservation without changing the colimit universe. The full equivalences extend symmetry, associativity and coherence. Zero arity is the object σ_C(1_C^⊗), with no spurious colimit condition on a terminal-category functor. Extend unit coherence with that fixed object. Active operations extend blockwise in precisely the variables in their fibers; inert maps remain canonical projections. No colimit condition is imposed in ignored variables.

## Depends on

- [The universal stabilization of a presentable category](universal-stabilization.md)

## Proof depends on

- [Currying separately colimit-preserving functors](../../accessible-and-presentable-categories/infinity-categories/accessibility-and-ind-categories/presheaves-and-ind-completions/accessible-category-constructions/separately-colimit-preserving-currying.md)
- [Stability of the FunL category](stable-colimit-preserving-functor-category.md)

## Sources

- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton, 2009 — [source edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Proposition5.5.3.8, Remark5.5.3.9 and pointwise colimits.
- Gaitsgory–Rozenblyum, A Study in Derived Algebraic Geometry, Vol. I, AMS, 2017, Chapter I.1: Some higher algebra — [source edition](https://people.mpim-bonn.mpg.de/gaitsgde/Book/HA.pdf), §6.1, tensor/multilinear universal property; derived arity extension in the proof.
