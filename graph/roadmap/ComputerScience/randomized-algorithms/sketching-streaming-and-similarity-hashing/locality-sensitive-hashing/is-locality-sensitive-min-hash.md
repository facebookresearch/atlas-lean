# MinHash is locality-sensitive for Jaccard distance

On the nonempty subsets of a
finite linearly ordered universe `U`, draw a permutation uniformly and hash each subset
by the minimum of its permuted image, represented in `WithTop U`. For Jaccard distance
`1 - |A ∩ B| / |A ∪ B|` and any real cutoffs `d₁ < d₂`, this law is `(d₁, d₂, 1 - d₁, 1 - d₂)`-sensitive (for unit-interval cutoffs `0 ≤ d₁ < d₂ ≤ 1`, the probability bounds `1 - d₁` and `1 - d₂` lie in `[0, 1]`; outside `[0, 1]` the corresponding distance tests may be vacuous and the bounds need not lie in `[0, 1]`). The union is nonempty, so the denominator is never
zero. The permutation seed space has the discrete measurable structure; no probability
assumption on the input subsets is needed.
This is the example in Leskovec, Rajaraman and Ullman, §3.6.2.

The arbitrary real cutoff version follows directly here from the uniform-permutation MinHash collision law.
