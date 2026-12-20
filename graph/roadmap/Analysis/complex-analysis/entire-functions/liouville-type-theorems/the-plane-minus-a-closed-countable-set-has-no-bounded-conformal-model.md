# The plane minus a closed countable set has no bounded conformal model

Let $S\subseteq\mathbb C$ be closed and at most countable. Its complement $U=\mathbb C\setminus S$ is not biholomorphic to any subset of the open unit disc. The deleted points may accumulate in $S$; they do not have to be isolated.

## Depends on

- [Countable subsets of a set](../../../../SetTheory/infinitary-combinatorics/clubs-stationary-sets-and-normal-ideals/countable-subsets-of-a-set.md): the deleted set can be empty, finite or countably infinite.
- [Closed set](../../../../Topology/topological-spaces/open-and-closed-sets/closed-set.md): closedness is in the plane, so the complement is open.
- [Biholomorphic maps between open sets of the plane](../../geometric-function-theory/riemann-mapping-theorem/is-biholomorphic-on.md): a biholomorphism onto a plane domain would in particular be holomorphic and injective.
- [Open unit disc](../../geometric-function-theory/riemann-mapping-theorem/unit-disk.md): a disc-valued map is bounded by one in modulus.

## Proof depends on

- [Cardinality of a bounded open interval](../../../../SetTheory/cardinal-arithmetic/cardinalities-of-real-intervals/bounded-open.md): every open disc contains a real interval translated into the disc, so it cannot lie in $S$. Thus $U$ is dense in the plane. Let $f:U\to\mathbb D$ be holomorphic.
- [Continuous maps into a Hausdorff space that agree on a dense set are equal](../../../../Topology/general-topology/hausdorff-separation/continuous-maps-agree-on-dense.md): take the union $V$ of all open sets on which $f$ has a holomorphic extension agreeing with $f$ wherever originally defined. This includes $U$. On any open overlap, $U$ is dense, so the extensions agree there and glue to a single holomorphic $F$ on $V$. The same density gives $|F|\le1$ on $V$.
- [Baire category theorem for completely pseudometrizable spaces](../../../../Topology/general-topology/baire-category-theorem.md): the residual set $E=\mathbb C\setminus V$ is closed and contained in $S$. If nonempty, it is a complete countable metric space. Were it to have no isolated points, the complements of its singletons would be countably many relatively open dense sets with empty intersection, contrary to Baire. Hence a disc about some $a\in E$ meets $E$ only at $a$.
- [Riemann's theorem on removable singularities: a function holomorphic on an open set except at one point, and bounded there, extends holomorphically across that point](../../cauchy-theory/isolated-singularities-laurent-series-and-residues/isolated-singularities/riemann-removable-singularity.md): $F$ is holomorphic and bounded on this punctured disc. It extends across $a$, giving another extension agreeing with $f$ on the original points there. The full disc therefore belongs to the defining union $V$, contrary to $a\in E$. Thus $E$ is empty.
- [An entire function of sublinear growth is constant](exists-const-of-differentiable-of-tendst.md): the resulting entire $F$ is bounded, so $F(z)/z\to0$ as $|z|\to\infty$ and $F$ is constant. Thus every holomorphic map $U\to\mathbb D$ is constant. The dense open set $U$ has more than one point, ruling out a biholomorphism.

## Related topics

- [Bounded holomorphic functions on the punctured plane are constant](eq-on-const-of-differentiable-on-compl-z.md): the one-puncture constancy result addresses a single isolated singularity. The residual-set argument also covers accumulating punctures.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=159), v1.10 (November 5, 2026), §6.3. The non-equivalence is posed as an exercise in Exercise 6.3.8, printed p. 159. Its hint supplies the isolated-point fact for nonempty closed countable sets. Apply it to the remaining obstruction to extension, not just to the originally deleted set. For bounded removal and Liouville see Theorem 5.2.2, p. 125, and Theorem 3.3.10, p. 80.
