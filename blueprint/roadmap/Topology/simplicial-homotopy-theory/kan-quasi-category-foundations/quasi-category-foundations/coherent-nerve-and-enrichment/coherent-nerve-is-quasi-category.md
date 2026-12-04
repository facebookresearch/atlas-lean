# Coherent nerves with Kan mapping objects are quasi-categories

If every mapping simplicial set of a simplicial category C is a Kan complex, then
N_hc(C) is a quasi-category.

## Proof sketch

A map of an inner horn into the coherent nerve is a compatible partial simplicial
functor from its coherent realization. The realization describes the missing mapping
data by a cube; the Kan lifting property fills this data and extends the functor across
the simplex.

## Sources

- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton University Press (2009), corrected author edition of 2 August 2012 — [checked edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Proposition 1.1.5.10, statement and proof.
- ATLAS maintained library at 0eacee4269d7ef118d45f0bce817555d7def6114 — [checked edition](https://github.com/facebookresearch/atlas-lean/blob/0eacee4269d7ef118d45f0bce817555d7def6114/MathlibExt/AlgebraicTopology/CategoricalSource/NerveQuasicategory.lean), CategoryTheory.SimplicialNerve.quasicategory, complete proof.
