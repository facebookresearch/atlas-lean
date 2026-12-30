# Identifiable linear combinations of stacking parameters

In the [nearest-neighbor model](nearest-neighbor-model-of-duplex-stability.md),
let $S\in\mathbb R^{M\times N}$ be the stacking design matrix, where $M$ is the
number of measured duplexes and $N$ the number of fitted coefficients. A
stacking column contains the [counts](nearest-neighbor-doublet-counts.md) for
one class. Write $P\in\mathbb R^M$ for the observations (for example, standard
free energies) after subtracting contributions known separately, and
$p\in\mathbb R^N$ for the coefficient vector.

For exact fitting, if $p_0$ solves $Sp=P$, all solutions are $p_0+\ker S$;
there are no exact solutions if $P$ is outside the range of $S$. For
unweighted least squares, the set of minimisers of $\lVert Sp-P\rVert_2^2$
is also $p_0+\ker S$ for any minimiser $p_0$.

For either nonempty fit set, $p\mapsto r\cdot p$, for $r\in\mathbb R^N$, has
one value throughout the set exactly when $r$ belongs to the row space of
$S$. The space of identifiable linear combinations has dimension
$\operatorname{rank} S$. In the [rank-eight cyclic case](cyclic-stacking-matrix-rank-bound.md)
with only the ten stacking columns, SantaLucia reports that the $AA/TT$ and
$GG/CC$ coefficients are individually identifiable (not read; unverified).
In this case, all parameter vectors in the same fit set give the same modeled
stacking sum on every cyclic word. These are uniqueness claims within the
model, not guarantees of empirical accuracy.

## Context

SantaLucia discusses the ambiguity of the fitted parameters and the choice
of a minimum-norm fit by singular-value decomposition (not read; unverified).

## Depends on

- [Nearest-neighbor doublet counts](nearest-neighbor-doublet-counts.md)

## Proof depends on

- [Rank bound and kernel of a cyclic stacking matrix](cyclic-stacking-matrix-rank-bound.md)
- [A linear form vanishing on a common kernel lies in the span](../../../../LinearAlgebra/linear-maps-and-duality/dual-spaces-and-linear-functionals/form-vanishing-on-common-kernel-lies-in-span.md)

## Sources

- [J. SantaLucia Jr., *A unified view of polymer, dumbbell, and oligonucleotide DNA nearest-neighbor thermodynamics* (Methods, The Rank of the Stacking Matrix; ref. 10 as cited there)][santalucia1998unified], *Proceedings of the National Academy of Sciences USA* 95(4) (1998), 1460–1465, [DOI](https://doi.org/10.1073/pnas.95.4.1460). The [open-access copy](https://pmc.ncbi.nlm.nih.gov/articles/PMC19045/) is recorded as read at that subsection: column rank and invariants, eight for polymers due to the composition constraints, nine for dumbbells, full parameter sets for oligonucleotides, nonunique least-squares parameters and the SVD solution, and uniqueness of $AA/TT$ and $GG/CC$. The eight independent sequences credited to Vologodskii and coauthors are displayed as an image.
