# Minimum cycle cover weight is at most the shortest superstring length

For a finite nonempty substring-free set $S$ of nonempty strings, with distance graph $G_S$
([overlap and distance graphs](overlap-and-distance-graphs-of-a-set-of-strings.md)),

$$\mathrm{CYC}(G_S) \le \mathrm{TSP}(G_S) \le \mathrm{OPT}(S).$$

## Depends on

- [Overlap and distance graphs of a set of strings](overlap-and-distance-graphs-of-a-set-of-strings.md)

## Remarks

The source's claims beyond the statement above. Blum, Jiang, Li, Tromp and Yannakakis give a sharper bound:
for a shortest superstring whose first and last input strings are $f$ and $l$,
$\mathrm{TSP}(G_S) \le \mathrm{OPT}(S) - \mathrm{ov}(l, f)$. Closing the superstring to a Hamiltonian cycle lets $l$ overlap
$f$, so $l$ costs $d(l, f)$ and not its whole length (Sec. 2, p. 5).

## Sources

- A. Blum, T. Jiang, M. Li, J. Tromp and M. Yannakakis, "Linear approximation of shortest superstrings", *J. ACM* 41 (1994), 630–647, <https://doi.org/10.1145/179812.179818>, read in the authors' preprint <https://www.cs.cmu.edu/~avrim/Papers/superstring.pdf> (page numbers of the preprint): Sec. 2, p. 5, and Sec. 3, p. 7.
