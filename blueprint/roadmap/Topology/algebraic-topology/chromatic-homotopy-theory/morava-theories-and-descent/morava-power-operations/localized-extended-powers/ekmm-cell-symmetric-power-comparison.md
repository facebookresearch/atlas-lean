# EKMM cell-module models for symmetric powers

Let $R$ be a $q$-cofibrant commutative $S$-algebra and $M$ a cell
$R$-module in the EKMM model. For $m\ge1$, the projection

$$
(E\Sigma_m)_+\wedge_{\Sigma_m} M^{\wedge_R m}
\longrightarrow M^{\wedge_R m}/\Sigma_m
$$

is a homotopy equivalence of underlying spectra. The weight-zero
summand is $R$ on both sides. In this model a cofibrant commutative
base preserves the needed cell constructions (including the passage
from free cell spectra to free $R$-modules), and relative symmetric
powers use the filtration by the number of factors in the submodule.

## Proof sketch

For a free $R$-cell module on a cell spectrum, the operadic smash
model inserts the free linear-isometries action before forming
orbits. The projection compares this action with its product with
$E\Sigma_m$. For a relative cell attachment, filter the $m$-fold
power by how many factors come from the old submodule; each stratum
has the product stabilizers of that partition. Induction on the
arity and passage through the cell filtration extend the comparison
to cell modules.

## Depends on

- [Module spectra over a ring spectrum](../../../../stable-homotopy-theory/stable-structure/stable-limits-and-exactness/module-spectra.md)
- [Relative smash product of module spectra](../../../relative-smash-of-module-spectra.md)
- [Homotopy orbits of a spectrum](../../../../stable-homotopy-theory/stable-structure/homotopy-groups-and-t-structures/homotopy-orbits-of-spectrum.md)

## Expansion

Use the internal EKMM smash, not an arbitrary point-set tensor. Construct
the linear-isometries action on free modules, then the relative
symmetric-power filtration and its equivariant orbit comparisons for
cell attachments over a $q$-cofibrant commutative base.

## Sources

- A. D. Elmendorf, I. Kriz, M. A. Mandell, and J. P. May, [*Rings, Modules, and Algebras in Stable Homotopy Theory*](https://www.math.uchicago.edu/~may/BOOKS/EKMM.pdf), Mathematical Surveys and Monographs 47, American Mathematical Society, 1997, Chapter III, Theorem 5.1 and proof, pp. 64–65; Chapter VII, §6, for the cell and cofibrant base hypotheses.
