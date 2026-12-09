# Computational Topology

## Mathematical overview

Computational topology asks what can be computed about a space given a finite description, such as a list of simplices. Three questions lead to different reading routes: computing an invariant of one complex, tracking an invariant through a family of complexes, and deciding whether an input has a given topological property.

### Homology of a finite complex

Start with a finite simplicial complex. Its oriented simplices give bases for the simplicial chain groups, and their faces determine the boundary matrices. Kernels modulo images give homology; over a field, row reduction gives the Betti numbers. The [chains route for simplicial filtrations](topological-data-analysis/persistent-homology-of-simplicial-filtrations/README.md#chains) works over $\mathbb F_2$, so signs in the boundary are immaterial. The [cellular chain complex](../algebraic-topology/homology-cohomology/cellular-chain-complex.md) provides a related computation for CW complexes. See [Homology and cohomology](../algebraic-topology/homology-cohomology/README.md) for the underlying invariants.

### Topological Data Analysis

A finite point cloud in a metric space is discrete as a subspace, but distances between its points carry geometric information. Build a filtration of [simplicial complexes from point clouds](topological-data-analysis/simplicial-complexes-from-point-clouds/README.md) and retain the maps between their homology groups, not just a Betti number at each scale. Follow [persistent homology of simplicial filtrations](topological-data-analysis/persistent-homology-of-simplicial-filtrations/README.md), then [persistence modules and barcodes](topological-data-analysis/persistence-modules-and-barcodes/README.md) and [stability](topological-data-analysis/persistence-stability-and-filtrations/README.md). [Mapper](topological-data-analysis/mapper/README.md) is a different way to summarize data. For clustering, compare zero-dimensional persistence with [single-linkage clustering](../../ComputerScience/machine-learning/unsupervised-learning/single-linkage-hierarchical-clustering/README.md).

### Decision problems

Computing homology is not the same as recognizing a space or deciding whether a map extends. Start with the [decision problems for finite complexes and maps](../simplicial-homotopy-theory/undecidable-problems-for-complexes-and-maps/README.md), including [simple connectivity of finite 2-complexes](../simplicial-homotopy-theory/undecidable-problems-for-complexes-and-maps/simple-connectivity-of-2-complexes-undecidable.md). Compare [knot decision problems](../knot-theory/undecidable-knot-problems/README.md) and [manifold decision problems](../manifolds-geometric-topology/undecidable-problems-in-manifold-topology/README.md). Read the specified input class and dimension before comparing any two results.

### Sources

Herbert Edelsbrunner and John Harer, [*Computational Topology: An Introduction*](https://doi.org/10.1090/mbk/069), American Mathematical Society, 2010; Chapters III–VIII, from complexes and homology through persistence and stability. Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), §2.2, for cellular homology.

## Contents

- [Topological Data Analysis](topological-data-analysis/README.md)
