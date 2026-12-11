# Canonical maximal unitigs keep the reliable canonical `k`-mers

Let `c` be the complement
map of the alphabet and let `U` satisfy Definition 1 for the multiset `R` with `k`-mer size `k` and
abundance threshold `a` (`IsCanonicalMaximalUnitigSet c k a R U`). Then a string `q` of length
`k` or its reverse complement `(q.map c).reverse` occurs in a string of `U` exactly when
`a ≤ occCn c q R`.

## Sources

- A. Cracco, A. I. Tomescu, "Extremely fast construction and querying of compacted and colored de Bruijn graphs with GGCAT", Genome Research 33(7) (2023) 1198-1207, Methods, Definition 1 (Condition 1, same canonical `k`-mer multiset with abundances).
