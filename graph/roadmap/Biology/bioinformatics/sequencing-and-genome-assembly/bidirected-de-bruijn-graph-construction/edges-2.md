# Edges of the bidirected de Bruijn graph

The node-centric bidirected de Bruijn graph
`G_bid(K)` of a set `K` of canonical `k`-mers is the overlap-closed labelled bidirected graph whose
vertices and labels are the words of `K`: its edges are the unordered pairs `{p, q}` (`Sym2`) of
vertex sides (`sides K`) with the oriented overlap `IsOverlap c p q`, one edge for each choice of
the two sides. An edge `{p, p}` is an inverted loop.

## Sources

- A. Rahman and P. Medvedev, "Assembler artifacts include misassembly because of unsafe unitigs and underassembly because of bidirected graphs", Genome Research 32(9) (2022) 1746–1753, doi:10.1101/gr.276601.122, Methods (Preliminaries: Bidirected dBG; Walks and unitigs in bidirected graphs).
