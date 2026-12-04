# Pullbacks of accessible categories

The infinity-categorical pullback of accessible functors p:X→Y and q:Y′→Y is accessible.
Its projections are accessible; a functor from an accessible C into the pullback is
accessible iff both projected functors are accessible.

## Proof sketch

At a common κ, filtered colimits in the pullback are pointwise. Increase to τ so p,q
preserve τ-compact objects; compatible compact pairs are essentially small and compact
by the mapping-space pullback criterion. For every object, the compatible
compact-approximation category is τ-filtered with cofinal projections, so its diagram
has the required colimit pointwise. Apply the compact-generator characterization.
Continuity of a functor into the pullback is likewise detected by the two pointwise
components.

## Depends on

- [Accessible infinity-category](accessible-infinity-category.md)
- [Accessible functor of infinity-categories](accessible-infinity-functor.md)

## Proof depends on

- [Compact approximations in accessible pullbacks](accessible-pullback-compact-approximation.md)
- [Compact objects in a category pullback](compact-objects-in-category-pullbacks.md)
- [Accessibility from compact generators](accessible-infinity-category-characterization.md)
- [Colimits in functor infinity-categories are pointwise](../../../higher-categories/infinity-category-theory/limits-and-kan-extensions/pointwise-functor-colimits.md)

## Sources

- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton, 2009 — [checked edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Proposition 5.4.6.6 and complete proof, pp443–444; the functor projection criterion is on the pullback.
