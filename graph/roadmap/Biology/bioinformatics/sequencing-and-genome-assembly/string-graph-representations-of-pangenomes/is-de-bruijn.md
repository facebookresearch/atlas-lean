# De Bruijn graph of length `k`

**De Bruijn graph of length `k`** (Section 2.3): every label is a word of length `k`, distinct
vertices have distinct labels, and every edge `⟨v, w⟩` joins vertices whose labels overlap in
`k - 1` letters, `l(v)[2..k] = l(w)[1..k-1]`. The overlap is written with the de Bruijn edge
`DeBruijn.kmerEdge u = (u.dropLast, u.tail)` of a word `u`: the suffix `(l v).tail` of `l(v)` equals
the prefix `(l w).dropLast` of `l(w)`.
