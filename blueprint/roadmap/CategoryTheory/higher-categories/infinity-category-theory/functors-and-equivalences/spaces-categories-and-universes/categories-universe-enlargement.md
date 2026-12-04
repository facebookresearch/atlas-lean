# Universe enlargement is fully faithful on infinity-categories

For U contained in V contained in W, the canonical inclusion Cat_U→Cat_V is fully
faithful. Its essential image consists of infinity-categories equivalent to a U-small
quasi-category; noninvertible transformations remain in their full functor categories,
while the mapping spaces of Cat_U and Cat_V take the maximal Kan cores.

## Proof sketch

For U-small quasi-categories C,D, the functor simplicial set and its maximal core are
unchanged except for universe lifting. Those are exactly the enriched mapping objects
defining Cat_U and Cat_V. The coherent-nerve mapping comparison gives full faithfulness,
and equivalence invariance gives the stated essential image.

## Depends on

- [The infinity-category of small infinity-categories](infinity-category-of-small-infinity-categories.md)
- [Fully faithful functor of infinity-categories](../functors-and-adjunctions/fully-faithful-infinity-functor.md)
- [The maximal core of a quasi-category is Kan](../../../../../Topology/simplicial-homotopy-theory/kan-quasi-category-foundations/quasi-category-foundations/mapping-spaces-and-cores/quasi-category-core-is-kan.md)

## Proof depends on

- [Coherent nerve preserves derived mapping spaces](../../../../../Topology/simplicial-homotopy-theory/kan-quasi-category-foundations/quasi-category-foundations/coherent-nerve-and-enrichment/coherent-nerve-mapping-comparison.md)

## Sources

- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton University Press (2009), corrected author edition of 2 August 2012 — [checked edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Definition 3.0.0.1 and Remarks 3.0.0.4–3.0.0.5; mapping comparison Theorem 2.2.0.1.
