# Vertices of the doubled de Bruijn graph

For a letter map `c : α → α`, the complement,
and a finite set `K` of words, the set `K ∪ K̄` of the words of `K` and of their reverse
complements `rc c x` (`BidirectedDeBruijn.rc`: the word reversed, each letter complemented). The
doubled de Bruijn graph `G_dbl(K) = G_basic(K ∪ K̄)` is the node-centric de Bruijn graph
`CompactedDeBruijn.deBruijnAdj (doubled c K)` on this set: an edge `x → y` joins `x, y ∈ K ∪ K̄`
when `suf(x) = pre(y)`, which for `k`-mers is `x.tail = y.dropLast`.

## Sources

- A. Rahman and P. Medvedev, "Assembler artifacts include misassembly because of unsafe unitigs and underassembly because of bidirected graphs", Genome Research 32(9) (2022) 1746–1753, doi:10.1101/gr.276601.122, Methods (Preliminaries: Strings and Directed dBGs).
