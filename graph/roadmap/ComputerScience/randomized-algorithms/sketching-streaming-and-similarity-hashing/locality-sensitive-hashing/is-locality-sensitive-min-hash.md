# MinHash is locality-sensitive for Jaccard distance

On the nonempty subsets of a
finite linearly ordered universe `U`, draw a permutation uniformly and hash each subset
by the minimum of its permuted image, represented in `WithTop U`. For Jaccard distance
`1 - |A ∩ B| / |A ∪ B|` and `d₁ < d₂` (dropping `0 ≤ d₁` and `d₂ ≤ 1` is derived here), this law is
`(d₁, d₂, 1 - d₁, 1 - d₂)`-sensitive. The union is nonempty, so the denominator is never
zero. The permutation seed space has the discrete measurable structure; no probability
assumption on the input subsets is needed.
This is the example in Leskovec, Rajaraman and Ullman, §3.6.2.
