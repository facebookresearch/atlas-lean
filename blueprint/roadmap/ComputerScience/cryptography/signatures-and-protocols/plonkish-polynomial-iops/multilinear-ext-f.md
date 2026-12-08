# Multilinear extension of an `F`-valued Boolean function

Let `F` be a field,
`s` a natural number and `f : {0,1}^s → F`. The multilinear extension of `f` at
`r ∈ F ^ s` is `∑ b, f b * ∏ i, (if b i then r i else 1 - r i)`. This generalizes
`MetaMathlibExt.Complexity.KeyTheorems.Algebrization.multilinearExt`, which is the
`Bool`-valued case.
