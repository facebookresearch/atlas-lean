# Topology

## Mathematical overview

Topology studies spaces, continuous maps, and the structures and invariants that arise from them. Start with one of these four routes.

[General Topology](general-topology/README.md). Start with [topological spaces](topological-spaces/topological-space.md), [continuous maps](topological-spaces/continuous-map.md), [connectedness](general-topology/connectedness/README.md), [separation](general-topology/hausdorff-separation/README.md), and [compactness](compactness/README.md). Metric spaces, uniform spaces, and dimension theory develop these ideas further.

[Algebraic Topology](algebraic-topology/README.md). Study spaces through [coverings](algebraic-topology/covering-spaces-and-quotient-coverings/README.md), [fundamental groups](algebraic-topology/fundamental-group/README.md), [homology and cohomology](algebraic-topology/homology-cohomology/README.md), and [CW complexes](algebraic-topology/cellular-methods/README.md). The scope includes calculations such as [the Hurewicz theorem in degree one](algebraic-topology/homology-cohomology/hurewicz-theorem/README.md) and [homotopy groups of spheres](algebraic-topology/sphere-calculations/README.md).

[Knots](knot-theory/README.md). Begin with [ambient isotopy](knot-theory/knots-links-and-ambient-isotopy/README.md) and [diagrams](knot-theory/knot-diagrams/README.md). Continue through [slice knots](knot-theory/slice-knots/README.md) or geometric questions such as [ropelength](knot-theory/ropelength-and-crossing-number/README.md), [distortion](knot-theory/distortion-of-knots/README.md), and [quadrisecants](knot-theory/quadrisecant-theorem/README.md).

[Homotopy Theory](homotopical-algebra/README.md). Compare models and constructions up to weak equivalence. This route starts with model categories and leads to [simplicial methods](simplicial-homotopy-theory/README.md), [spectra](algebraic-topology/stable-homotopy-theory/README.md), and [chromatic homotopy](algebraic-topology/chromatic-homotopy-theory/README.md). For abstract localization or specific higher-category presentations as such, see [Category Theory](../CategoryTheory/README.md).

### Topological algebra

In [Topological Groups](topological-groups/README.md), start with continuity of the group operations, then study [metrizability](topological-groups/birkhoff-kakutani-metrization.md) and [profinite completion](topological-groups/profinite-completion-of-topological-groups/README.md). For a topological group, this completion uses the finite quotients by [open normal subgroups of finite index](topological-groups/profinite-completion-of-topological-groups/index-2.md). For algebraic questions on finite quotients, see [Groups](../GroupTheory/profinite-and-topological-groups/README.md).

In a topological ring, addition, negation, and multiplication are continuous. For example, in the $I$-adic topology on a commutative ring, the powers of an ideal $I$ form a neighbourhood basis at zero. See [adic completion](../RingTheory/local-rings/adic-completion/README.md) for completion in this topology.

[Topological Modules](topological-modules/README.md) covers modules with continuous addition and scalar multiplication, and the continuous linear maps between them. One example is the [weak-star topology](topological-modules/weak-star-topology.md) on a continuous dual, the topology of pointwise convergence on the original space. See [Modules](../RingTheory/modules/README.md) for algebraic module theory.

### Locales

Every topological space has a [locale](categorical-topology/README.md#locales) given by its frame of opens. A continuous map acts on opens by inverse image. See [categories of spaces](categorical-topology/README.md) for how the points of this frame recover the original space when it is sober.

### Sheaves on Spaces

[Sheaves on Spaces](sheaves-on-spaces/README.md) describe how local data glue over open covers. For sheaves on general sites, see [Sites and Sheaves](../CategoryTheory/sites-and-sheaves/README.md); for the resulting categories of sheaves, continue to [Toposes](../CategoryTheory/topos-theory/README.md).

### Other routes

[Descriptive set theory](descriptive-set-theory/README.md) includes characterizations of Cantor and Baire spaces and the [Banach–Mazur game](descriptive-set-theory/banach-mazur-game/README.md). [Manifolds and geometric topology](manifolds-geometric-topology/README.md) runs from the
[classification of surfaces](manifolds-geometric-topology/classification-of-surfaces/README.md) to the
[Poincaré conjecture](manifolds-geometric-topology/poincar-conjecture/README.md) in dimensions three, four and at least
five and the [annulus theorem](manifolds-geometric-topology/annulus-theorem/README.md) in dimensions at least four. The
[Hilbert cube](continua-infinite-dimensional/hilbert-cube/README.md) and
[absolute retracts](continua-infinite-dimensional/absolute-retracts/README.md) belong to continuum theory and
infinite-dimensional topology.

Topology also reaches data. Topological data analysis builds
[simplicial complexes from point clouds](algebraic-topology/topological-data-analysis/simplicial-complexes-from-point-clouds/README.md) at every
scale, summarizes their homology by [persistence modules and barcodes](algebraic-topology/topological-data-analysis/persistence-modules-and-barcodes/README.md),
and draws data sets with [Mapper](algebraic-topology/topological-data-analysis/mapper/README.md); its zero-dimensional part is
[single-linkage hierarchical clustering](../ComputerScience/machine-learning/unsupervised-learning/single-linkage-hierarchical-clustering/README.md).

For the sheaf-theoretic comparison with topological spaces, see [Condensed mathematics](../CondensedMathematics/README.md).

## Contents

- [General Topology](general-topology/README.md)
- [Algebraic Topology](algebraic-topology/README.md)
- [Knots](knot-theory/README.md)
- [Homotopy Theory](homotopical-algebra/README.md)
- [Topological spaces and continuous maps](topological-spaces/README.md)
- [Descriptive set theory](descriptive-set-theory/README.md)
- [Continuum theory and infinite-dimensional topology](continua-infinite-dimensional/README.md)
- [Topological groups](topological-groups/README.md)
- [Infinite sums and products](infinite-sums/README.md)
- [Categories of spaces and locales](categorical-topology/README.md)
- [Topological modules and vector spaces](topological-modules/README.md)
- [Manifolds and geometric topology](manifolds-geometric-topology/README.md)
- [Compactness and compactifications](compactness/README.md)
- [Spaces of continuous functions](function-spaces/README.md)
- [Uniform spaces](uniform-spaces/README.md)
- [Simplicial homotopy theory](simplicial-homotopy-theory/README.md)
- [Metric spaces](metric-spaces/README.md)
- [Ordered topological spaces](ordered-topological-spaces/README.md)
- [Sheaves on topological spaces](sheaves-on-spaces/README.md)
- [Not yet classified](not-yet-classified/README.md)
