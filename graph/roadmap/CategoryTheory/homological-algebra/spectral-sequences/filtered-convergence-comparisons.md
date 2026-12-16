# Complete and unbounded convergence comparisons

The degreewise bounded case and its additive and multiplicative extension problems are
covered by [convergence and extensions](convergence-and-extensions.md), based on the
[filtered-complex construction](filtered-complexes.md). The further scope here is complete
and unbounded convergence, comparison of abutments, and multiplicative structure.

For an integer filtration outside those bounds, identify the limiting page and the induced
filtration on homology under the stated exhaustion, separation, completeness and derived-limit
conditions. A comparison of pages yields a comparison of abutments only after the relevant
convergence theorem is established. Derived-limit terms record possible obstructions in a
complete tower.

Filtered pairings give the multiplicative refinement, with their signs and filtration degrees.
The first-quadrant partial-total filtration is an example of the bounded branch; it does not
supply a hypothesis for every integer filtration. Ordinary bounded totals and completed
unbounded totals retain their distinct support conditions.

## Expansion

Reuse the existing degreewise bounded convergence theorem when its hypotheses hold, then
develop the separate complete and unbounded comparisons. Identify edge
maps, filtration extensions and the precise comparison criterion. Build multiplicative
convergence from actual filtered products. Derive the abutment identification instead of
assuming it, and expose where derived-limit obstructions vanish.
The complete unbounded branch uses derived inverse systems; finite-diagonal convergence
retains its separate route.

### Native infinity and the same total target

Organize the native infinity construction around the actual finite-page cycle
subobjects and boundary subobjects in the original starting page. Their decreasing
intersection and increasing union give the genuine infinity quotient. Finite-start
restart and coordinate changes compare that quotient through the original projections;
finite-page comparison retains its actual page-map hypotheses.

A further convergence comparison identifies this quotient with the graded pieces of
homology of the same filtered total complex. Keep the finite-window cycle images and
their representative-lifting kernels explicit. Prove any derived-limit vanishing used
by the lift; a page identification or a completed total alone does not supply it.
For an exact additive target functor, state separately its preservation of the countable
cycle and boundary diagrams used in the infinity construction.

## Depends on

- [Filtered complexes](filtered-complexes.md)
- [Degreewise bounded convergence and extension problems](convergence-and-extensions.md)
- [The derived category](../homotopy-and-derived-categories/derived-category.md)

## Proof depends on

- [Exact couples](exact-couples.md)
- [Derived inverse systems for the complete unbounded branch](../resolutions-and-derived-functors/derived-inverse-systems-and-completion.md)
- [Milnor sequences for countable complete towers](../../../AlgebraicGeometry/grothendieck-topologies/first-pro-etale-cohomology/milnor-sequences-for-derived-limits.md)

## Publication supplement

15 December 2026. Public source for [native restart](https://github.com/facebookresearch/atlas-lean/pull/54713)
and [finite-page comparison with exact target transport](https://github.com/facebookresearch/atlas-lean/pull/54731)
provides the native comparison framework. Native validation is pending; the same-total
convergence and cycle-image lifting obligations remain separate milestones.

## Sources

- Charles A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994, [book](https://doi.org/10.1017/CBO9781139644136), “Spectral Sequences”.
- J. Michael Boardman, [*Conditionally convergent spectral sequences*](https://doi.org/10.1090/conm/239/03597), Contemporary Mathematics, 1999.
- Sergei I. Gelfand and Yuri I. Manin, *Methods of Homological Algebra*, second edition, Springer, 2003, [Derived Categories and Derived Functors](https://doi.org/10.1007/978-3-662-12492-5_3).


## Further public source, 15 December 2026

[Boundary and class-map transport](https://github.com/facebookresearch/atlas-lean/pull/54790),
[all-integer horseshoe data](https://github.com/facebookresearch/atlas-lean/pull/54802) and
[exact-target infinity coherence](https://github.com/facebookresearch/atlas-lean/pull/54799)
provide coefficient and resolution maps for the existing filtration programme. Native
validation is pending. The filtration on ordinary total homology, its genuine infinity
grades and the same-sequence edge maps remain separate development requirements.
