# Concavity in term frequency

With a nonnegative coefficient `0 ≤ w`, a positive
saturation parameter `0 < k`, and a positive length-normalization factor
`0 < bm25LengthNorm b docLen avgLen`, the BM25 term score `tf ↦ bm25TermScore w tf k b docLen
avgLen` is concave on nonnegative term frequencies `Set.Ici 0`.
