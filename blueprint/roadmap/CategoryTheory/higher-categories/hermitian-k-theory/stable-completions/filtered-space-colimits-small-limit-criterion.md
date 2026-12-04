# Filtered space colimits and small limits

For an infinite regular cardinal κ and a U-small infinity-category I, I is κ-filtered exactly when colim_I:Fun(I,Spc_U)→Spc_U preserves κ-small limits. In particular filtered space colimits preserve finite homotopy limits.

## Proof sketch

The forward implication is the existing canonical κ-filtered space-colimit theorem. For the converse, a κ-small diagram in I^op with no cone gives a limit of representable presheaves whose pointwise values are empty. Its colimit is initial. If colim_I preserves the indicated limits, that same colimit is the limit of the constant contractible realizations of the representables and is terminal, a contradiction. This is the full source converse; the forward result is reused without a second proof or credit.

Here Yoneda is I^op→Fun(I,Spc_U): these are space-valued presheaves on I^op.

## Depends on

- [Space-valued presheaves on a small infinity-category](../../infinity-category-theory/yoneda-and-presheaves/infinity-presheaf-category.md)
- [Colimits in functor infinity-categories are pointwise](../../infinity-category-theory/limits-and-kan-extensions/pointwise-functor-colimits.md)

## Proof depends on

- [Filtered colimits and small limits of spaces](../../../limits-and-colimits/infinity-categorical-limits/filtered-colimits-small-limits-spaces.md)

## Expansion

1. Filtered spaces / finite spectral exactness with actual source proof support.

## Sources

- Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton University Press (2009), corrected author edition of 2 August 2012. — [publication](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf). Checked edition: Full corrected author text headed2August2012; numbered locators and printed pages refer to that edition. Proposition5.3.3.3 with full proof, pp.390–391.
