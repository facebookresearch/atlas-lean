# Overlap between strings in different cycles of an optimal cycle cover

Let $S$ be a finite nonempty substring-free set of nonempty strings and let $C$ be an optimal assignment of its distance
graph $G_S$ ([overlap and distance graphs](overlap-and-distance-graphs-of-a-set-of-strings.md)). If $c$ and $c'$ are two
different cycles of $C$, $s$ is a string of $c$ and $s'$ is a string of $c'$, then

$$\mathrm{ov}(s, s') < w(c) + w(c').$$

## Depends on

- [Overlap and distance graphs of a set of strings](overlap-and-distance-graphs-of-a-set-of-strings.md)

## Remarks

The source's claims beyond the statement above. Blum, Jiang, Li, Tromp and Yannakakis note: "The lemma is also implied by
the results in [4]", reference [4] being Fine and Wilf's paper on periodic functions (Sec. 3, p. 8).

## Sources

- A. Blum, T. Jiang, M. Li, J. Tromp and M. Yannakakis, "Linear approximation of shortest superstrings", *J. ACM* 41 (1994), 630–647, <https://doi.org/10.1145/179812.179818>, read in the authors' preprint <https://www.cs.cmu.edu/~avrim/Papers/superstring.pdf> (page numbers of the preprint): Sec. 3, Lemma 9 and its proof, p. 8, using Claims 2, 5 and 6 of Sec. 2, pp. 5–6.
