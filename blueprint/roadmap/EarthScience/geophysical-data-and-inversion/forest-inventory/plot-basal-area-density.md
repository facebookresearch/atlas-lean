# Basal area per hectare on measured ground

**Definition.** For a fully tallied fixed-area plot of horizontal area $a>0$ hectares, let $T$ be its eligible stems and $g_i$ the breast-height basal area of stem $i$ in m². Define the **plot basal-area density** by summing those areas and dividing by the surveyed land area:

$$
B=\sum_{i\in T}g_i,\qquad b=B/a.
$$

$B$ has units m²; $b$ has units m²/ha. The expansion factor $1/a$ has units per hectare when $a$ is expressed in hectares. A fully visited empty plot contributes zero basal area but still contributes its area. A plot with no area has no density.

## Why a split must not change the result

Partition the surveyed ground into finitely many disjoint pieces of positive areas $a_j$, and assign every stem to exactly one piece. Write $B_j$ for its summed stem area and $b_j=B_j/a_j$. Applying the weighted-mean definition with land area as the weight gives

$$
\frac{\sum_j a_j b_j}{\sum_j a_j}
=\frac{\sum_j B_j}{\sum_j a_j}=b.
$$

Both totals survive redrawing a boundary. Averaging the $b_j$ with one vote per piece instead answers “what is the density of an average piece?” Equal areas make those answers agree; unequal areas need not. This identity describes **measured land**, not the unvisited part of a stand. The [worked inventory](stand-basal-area-capstone.md) tests both distinctions.

## Area is not volume

Doubling a stem diameter quadruples its circular basal area. A diameter alone does not determine usable wood volume. In *Woodland Stewardship*, Table 2-1 gives **180** board feet for a 16-inch tree with two 16-foot merchantable logs and **240** for the same DBH with three. Read those cells as estimates under the table's log rule, not as cylinder geometry. Total tree height and merchantable height answer different questions; a local taper or volume model needs validation for its species, product and site.

## Depends on

- [Which stems belong to a fixed-area plot?](fixed-area-plot-tally.md)
- [From a diameter tape to stem basal area](stem-basal-area.md)

## Proof depends on

- [Which stems belong to a fixed-area plot?](fixed-area-plot-tally.md)
- [From a diameter tape to stem basal area](stem-basal-area.md)

## Sources

- DuPlissis et al., *Woodland Stewardship*, 3rd ed., [ch. 2, “Basal Area,” Fig. 2-6; “Tree Height” and “Tree Volume,” Table 2-1](https://open.lib.umn.edu/woodlandstewardship/chapter/conducting-a-woodland-inventory/), for summed cross sections per unit land and the product-specific volume example.
- University of Minnesota Duluth, [“Sampling Trees,” “Density” and “Basal Area”](https://wormwatch.d.umn.edu/research/research-methods/sampling-trees), for metric units and expansion from a fixed plot.
- NIST, *Dataplot Reference Manual*, ch. 2, [“Weighted Mean,” Description, equation (2-20)](https://www.itl.nist.gov/div898/software/dataplot/refman2/ch2/weigmean.pdf). The partition identity substitutes the additive basal-area totals into that definition.
