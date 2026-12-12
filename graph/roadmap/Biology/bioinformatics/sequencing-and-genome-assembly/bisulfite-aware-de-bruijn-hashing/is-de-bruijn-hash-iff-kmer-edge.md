# A de Bruijn hash maps de Bruijn edges to de Bruijn edges

For `1 ≤ m`, a map `h`
sending length-`m` words to length-`w` bit strings is a de Bruijn hash function exactly when, for
every word `x` of length `m + 1`, the fingerprints of the endpoints of its de Bruijn edge
`kmerEdge x = (x.dropLast, x.tail)` are the endpoints `kmerEdge y` of a bit string `y` of length
`w + 1`, that is, an edge of the order-`w` de Bruijn graph.

## Sources

- N. Prezza, F. Vezzi, M. Käller and A. Policriti, "Fast, accurate, and lightweight analysis of BS-treated reads with ERNE 2", *BMC Bioinformatics* 17 (Suppl 4) (2016) 69, Methods, "The dB-hash data structure", Definition 1 and the remark after it. https://doi.org/10.1186/s12859-016-0910-3
