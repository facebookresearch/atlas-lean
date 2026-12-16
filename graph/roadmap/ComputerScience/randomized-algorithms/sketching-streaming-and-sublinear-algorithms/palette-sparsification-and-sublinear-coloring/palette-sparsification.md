# Palette sparsification experiment and conflict graph

For a finite simple undirected
graph on `n` vertices, finite palettes `palette v`, and requested sizes `ℓ v`, there is a joint law
of sampled lists. At each vertex it is uniform over the subsets of size
`min (ℓ v) (palette v).card`, and the joint masses are products, expressing independence across
all vertices. Empty palettes and zero requested sizes give the unique empty subset.

For every list family and every assignment, list coloring the original graph is equivalent
to list coloring its conflict graph. Their encoded instances therefore have the same answer
under the existing `listColoringDec`. In the `(Δ + 1)`-coloring instance, with
`Δ = G.maxDegree`, every palette is exactly `Finset.Icc 1 (Δ + 1)`.
Colors are natural numbers, as in the prerequisite LIST COLORING representation.

The cited experiments are special cases. Assadi, Chen and Khanna (§1.1, Result 1) sample
logarithmically many colours from the common palette `[Δ + 1]`. Assadi and Yazdanyar (§3,
Theorem 2) use palettes of `deg(v) + 1` colours and sizes chosen from a random permutation; in
the proof of their Lemma 3.3 the conditional sample is "a random $\ell(v)$-subset of the
$\deg(v)+1$ colors in $S(v)$". This statement allows arbitrary finite palettes and requested
sizes, clipped to the palette size.

## Sources

- S. Assadi, Y. Chen, and S. Khanna, "Sublinear Algorithms for (Delta + 1) Vertex Coloring", SODA 2019, arXiv:1807.08886; S. Assadi and H. Yazdanyar, "Simple Sublinear Algorithms for (Delta+1) Vertex Coloring via Asymmetric Palette Sparsification", SOSA 2025; TheoretiCS 5 (2026), Article 3, arXiv:2502.17629.
