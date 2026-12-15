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

### Initial-page quotients and a finite first-coordinate strip

Construct the recursive cycle and boundary subobjects inside the actual
initial page, and identify their finite-stage quotients with the corresponding
pages. Define the limiting object from the intersection of these cycle
subobjects modulo the union of the boundary subobjects. State the smallness,
well-poweredness and wide-limit and coproduct hypotheses needed to form this
object in the ambient abelian category.

Derive quotient comparisons from the actual epimorphisms and saturated
subobjects. An intersection comparison for a family of monomorphisms must
retain its nonempty-family hypothesis, and image-of-intersection formulas
through a quotient must retain the kernel-containment condition. Prove a
one-page rebase comparison before extending coherence to longer changes of
the initial page.

For a cohomological spectral sequence with differential of bidegree
$(r,1-r)$, assume the first coordinate is supported in an interval
$a\leq p\leq b$. Propagate that support through subsequent pages and derive
the vanishing of incoming and outgoing differentials for $b-a<r$.
The bound guarantees stationarity from $\max(r_0,b-a+1)$. At an individual
position, retain the sharper incoming and outgoing bounds $p-a<r$ and
$b-p<r$. The second coordinate remains unbounded.

Identify this stationary page with the limiting initial-page quotient, using
the stabilization of the actual cycle and boundary towers. Include a two-column
example with a nonzero differential at the width bound to check the strict
inequality. Connecting this quotient to the associated graded of homology
requires the actual filtered-total construction and its convergence theorem;
record that bridge as a separate milestone with its own support or completeness
hypotheses.

## Depends on

- [Filtered complexes](filtered-complexes.md)
- [Degreewise bounded convergence and extension problems](convergence-and-extensions.md)
- [The derived category](../homotopy-and-derived-categories/derived-category.md)

## Proof depends on

- [Exact couples](exact-couples.md)
- [Derived inverse systems for the complete unbounded branch](../resolutions-and-derived-functors/derived-inverse-systems-and-completion.md)
- [Milnor sequences for countable complete towers](../../../AlgebraicGeometry/grothendieck-topologies/first-pro-etale-cohomology/milnor-sequences-for-derived-limits.md)

## Sources

- Charles A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994, [book](https://doi.org/10.1017/CBO9781139644136), “Spectral Sequences”.
- J. Michael Boardman, [*Conditionally convergent spectral sequences*](https://doi.org/10.1090/conm/239/03597), Contemporary Mathematics, 1999.
- Sergei I. Gelfand and Yuri I. Manin, *Methods of Homological Algebra*, second edition, Springer, 2003, [Derived Categories and Derived Functors](https://doi.org/10.1007/978-3-662-12492-5_3).
