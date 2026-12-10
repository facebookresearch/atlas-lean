# Entropy change when a leaf is split

Let the entries of `X` be nonnegative and let
`a ≤ c ≤ b`. Let `v` be the leaf coding the bins `a ≤ i < b`, placed at `a`, and let `T` be the
node with the two leaves `v₁` coding `a ≤ i < c` and `v₂` coding `c ≤ i < b`. Then the entropy
of `v` minus the entropy of `T` equals
`∑_{s = 1, 2} (g(v_s) - ∑_{i ∈ v_s} g({i})) / 2m * log₂ (V(v_s) / V(v))`.

## Sources

- Y. W. Zhang, M. B. Wang, S. C. Li, "SuperTAD: robust detection of hierarchical topologically associated domains with optimized structural information", Genome Biology 22:45 (2021), Methods, proof of Lemma 2.
