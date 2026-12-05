# A filtered-continuous exact stable functor preserves all colimits

Let G:D→C be an exact functor between U-presentable stable infinity-categories. If it preserves U-small filtered colimits, then it preserves all U-small colimits.

## Proof sketch

Exactness gives finite coproducts and pushouts. An arbitrary U-small coproduct is the filtered colimit over finite subsets of its finite subcoproducts, so G preserves it. Pushouts and these coproducts construct all U-small colimits by the skeletal construction of simplicial indexing sets; the same construction proves preservation.

## Depends on

- [Exact functors between stable ∞-categories](exact-functor-characterization.md)
- [Kappa-filtered infinity-category](../../accessible-and-presentable-categories/infinity-categories/accessibility-and-ind-categories/kappa-filtered-infinity-category.md)

## Proof depends on

- [Colimits in functor infinity-categories are pointwise](../infinity-category-theory/limits-and-kan-extensions/pointwise-functor-colimits.md)
- [Exact functors between stable ∞-categories](exact-functor-characterization.md)

## Sources

- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton University Press (2009), corrected author edition of 2 August 2012 — [source edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Propositions 4.4.2.6 and4.4.2.7, complete skeletal construction.
- Bhargav Bhatt and Daniel Halpern-Leistner, Tannaka duality revisited, Advances in Mathematics 316 (2017), 576–612, DOI 10.1016/j.aim.2016.08.040 — [source edition](https://arxiv.org/pdf/1507.01925v1), Proof of Theorem 4.1, stable right-adjoint cocontinuity from compact preservation.
