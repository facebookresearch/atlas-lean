# Pointwise right Kan extension

Fix U contained in V contained in W. Let u:C→D have U-small C and a possibly U-large V-small infinity-category D. Suppose each outgoing-arrow comma infinity-category C×_D D_(d/) is essentially U-small and E admits all limits indexed by these categories. Then restriction u*:Fun(D,E)→Fun(C,E) has a right adjoint Ran_u, with (Ran_u F)(d)=lim_(c,d→u(c))F(c). No other U-limits or all V-limits of E are assumed; the full functor categories are formed in W.

## Proof sketch

Apply the admitted-shape left Kan extension theorem to u^op and E^op. Its incoming-arrow comma categories become the opposites of the displayed outgoing-arrow categories, and their admitted colimits are precisely the stated limits in E. Opposing the adjunction gives the full right adjoint without enlarging the limit universe.

## Depends on

- [Limit in an infinity-category](../../higher-categories/infinity-category-theory/limits-and-kan-extensions/infinity-limit.md)
- [Infinity-categories of cones and cocones](../../higher-categories/infinity-category-theory/functors-and-equivalences/functors-and-adjunctions/cone-infinity-category.md)
- [Adjunction of infinity-categories](../../higher-categories/infinity-category-theory/functors-and-equivalences/functors-and-adjunctions/infinity-adjunction.md)
- [Functor objects into quasi-categories are quasi-categories](../../../Topology/simplicial-homotopy-theory/kan-quasi-category-foundations/quasi-category-foundations/quasi-categories-and-functors/functor-object-is-quasi-category.md)

## Proof depends on

- [Pointwise left Kan extension](pointwise-left-kan-extension.md)

## Sources

- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton University Press (2009), corrected author edition of 2 August 2012 — [source edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), §§4.3.2–4.3.3, duality applied to Lemma 4.3.2.13 and the left-adjoint theorem Proposition 4.3.3.7.
