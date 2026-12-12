# Minimum cycle cover weight is at most the shortest superstring length

For a finite nonempty substring-free set $S$ of nonempty strings, with distance graph $G_S$
([overlap and distance graphs](overlap-and-distance-graphs-of-a-set-of-strings.md)),

$$\mathrm{CYC}(G_S) \le \mathrm{TSP}(G_S) \le \mathrm{OPT}(S).$$

## Depends on

- [Overlap and distance graphs of a set of strings](overlap-and-distance-graphs-of-a-set-of-strings.md)

## Remarks

The source's claims beyond the statement above. Blum, Jiang, Li, Tromp and Yannakakis give the sharper
"$\mathrm{TSP}(G_S) \le \mathrm{OPT}(S) - \mathrm{ov}(\mathit{last}(s), \mathit{first}(s)) \le \mathrm{OPT}(S)$", for a shortest
superstring $s$, with the reason: "The reason is that turning any superstring into a Hamiltonian cycle by overlapping its
last and first substring saves on cost by charging $\mathit{last}(s)$ for only $d(\mathit{last}(s), \mathit{first}(s))$ instead
of its full length" (Sec. 2, p. 5).

## Sources

- A. Blum, T. Jiang, M. Li, J. Tromp and M. Yannakakis, "Linear approximation of shortest superstrings", *J. ACM* 41 (1994), 630–647, <https://doi.org/10.1145/179812.179818>, read in the authors' preprint <https://www.cs.cmu.edu/~avrim/Papers/superstring.pdf> (page numbers of the preprint): Sec. 2, p. 5, and Sec. 3, p. 7 ("so $\mathrm{CYC}(G_S) \le \mathrm{TSP}(G_S) \le \mathrm{OPT}(S)$").
