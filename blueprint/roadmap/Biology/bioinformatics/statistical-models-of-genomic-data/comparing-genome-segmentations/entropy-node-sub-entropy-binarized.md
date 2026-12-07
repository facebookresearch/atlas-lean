# Entropy change under binarization (Lemma 3)

Let the entries of `X` be nonnegative, let
a node `v`, placed at `a`, have children `c₁ :: cs`, and let `u` be the bins of the children
`cs`, from `a + width c₁` to `a + width c₁ + widthList cs`. Let `v'` be the node with the two
children `c₁` and `node cs`. Then the entropy of `v` minus the entropy of `v'` equals
`(g(u) - ∑_{c ∈ cs} g(c)) / 2m * log₂ (V(u) / V(v))`, Eq. (4); here `g(c)` runs over the bins of
the children in `cs` (`childBins`).

## Sources

- Y. W. Zhang, M. B. Wang, S. C. Li, "SuperTAD: robust detection of hierarchical topologically associated domains with optimized structural information", Genome Biology 22:45 (2021), Methods, Lemma 3 and Eq. (4).
