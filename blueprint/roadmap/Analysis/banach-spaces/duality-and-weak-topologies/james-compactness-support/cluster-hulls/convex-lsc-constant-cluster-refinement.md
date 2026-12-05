# A convex lower semicontinuous function is constant on a refined cluster hull

Let A be a nonempty closed convex subset of a Hausdorff locally convex real space (\(V\),\(\tau\)), let \(\varphi\):A→\(\mathbb{R}\) be convex and lower semicontinuous, and let (\(u_{n}\)) be a sequence in A such that every subsequence has a \(\tau\)-cluster point in A. There is a subsequence \(v\) such that \(\varphi\) is constant on the closed convex hull \(K_\tau(v)\) of its \(\tau\)-cluster points.

## Proof outline

Start with bounded values. Repeatedly separate a high cluster point from the lower half-sublevel, halve the oscillation, and diagonalize. Tail invariance and subsequence monotonicity force oscillation zero.

## Depends on

- [Closed convex hull of sequence cluster points](cluster-convex-hull.md)
- [Locally convex spaces over the real or complex field](../../locally-convex-spaces/theory/foundations/locally-convex-space.md)
- [Convex set](../../../../../Geometry/convex-geometry/convex-set.md)

## Proof depends on

- [A convex lower semicontinuous function is bounded on a refined cluster hull](convex-lsc-bounded-cluster-refinement.md)
- [Convex neighborhoods separate a point and a closed convex set](../separation/convex-neighborhood-separation.md)
- [Cluster hulls shrink under subsequences](cluster-hull-subsequence.md)
- [Removing finitely many terms preserves the cluster hull](cluster-hull-tail.md)

## Sources

- W. B. Moors, A Gentle Introduction to James’ Weak Compactness Theorem and Beyond, Methods of Functional Analysis and Topology 25 (2019), 35–83. [Source edition](https://mfat.imath.kiev.ua/article/2019/01/mfat_2019_01_1142.pdf). Lemma 3.11 and complete proof
