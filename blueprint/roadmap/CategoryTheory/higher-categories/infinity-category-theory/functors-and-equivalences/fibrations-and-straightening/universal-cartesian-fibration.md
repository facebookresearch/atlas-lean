# Universal Cartesian fibration

Fix U contained in a larger V contained in W. In the ambient V-model, there is a
Cartesian fibration over Cat_U^op whose fibre at C is equivalent to C. Every Cartesian
fibration over a V-small base with essentially U-small fibres is its pullback along the
classifying functor, uniquely up to coherent equivalence.

## Proof sketch

Construct in the ambient V-marked model: unstraighten the contravariant inclusion
diagram (Cat_U^op)^op=Cat_U→Cat_V, represented by inclusion of U-small quasi-categories
into V-marked simplicial sets. Fibre/evaluation gives the point-unstraightening
canonically equivalent to C, retaining essential U-size. The bounded-fibre
classification and base-change comparison give the universal pullback property.

## Depends on

- [Cartesian fibrations classify contravariant category-valued diagrams](cartesian-fibration-classification.md)

## Proof depends on

- [Marked straightening and unstraightening are Quillen equivalent](marked-straightening-is-a-quillen-equivalence.md)
- [Unstraightened fibres agree with diagram evaluation](unstraightening-fibre-evaluation.md)
- [Unstraightening commutes with base change](unstraightening-base-change.md)
- [Universe enlargement is fully faithful on infinity-categories](../spaces-categories-and-universes/categories-universe-enlargement.md)

## Sources

- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton University Press (2009), corrected author edition of 2 August 2012 — [checked edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), §3.3.2 construction of Z → Cat_∞^op; Definition 3.3.2.2 and Remark 3.3.2.3.
