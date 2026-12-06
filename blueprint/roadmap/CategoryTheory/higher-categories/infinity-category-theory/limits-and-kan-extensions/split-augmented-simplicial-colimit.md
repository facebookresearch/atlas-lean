# A split augmented simplicial object is an absolute colimit

Let Uplus: N(Delta_plus)^op→C be an augmented simplicial object. Let Delta_infinity have
finite linearly ordered sets J as objects and maps J∪{infinity}→Jprime∪{infinity}
preserving the final distinguished infinity. If Uplus extends to N(Delta_infinity)^op,
then its augmentation is a colimit. Every functor out of C preserves this colimit, since
it preserves the specified splitting.

## Proof sketch

The source reindexes the split diagram using pairs of a finite order and an
upward-closed subset. Quillen A identifies a cofinal unaugmented subcategory, while the
nonempty distinguished subsets give a left-Kan contraction to the augmentation.
Composing the splitting with any functor repeats the same argument.

## Depends on

- [Split simplicial objects relative to a right adjoint](../functors-and-equivalences/functors-and-adjunctions/g-split-simplicial-object.md)
- [Geometric realization of a simplicial object](../functors-and-equivalences/functors-and-adjunctions/simplicial-geometric-realization.md)

## Proof depends on

- [Higher Quillen Theorem A](../../../adjunctions-and-kan-extensions/infinity-kan-extensions/higher-quillen-theorem-a.md)
- [Cofinal reindexing preserves infinity-categorical colimits](../../../adjunctions-and-kan-extensions/infinity-kan-extensions/cofinality-colimit-invariance.md)

## Sources

- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton University Press (2009), corrected author edition of 2 August 2012 — [checked edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Lemma 6.1.3.16, exact Delta_infinity definition and complete proof.
