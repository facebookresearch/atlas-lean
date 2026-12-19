# Monge inequality for string overlaps

Let $u, u^+, v^-, v$ be strings, not necessarily different, such that
$\mathrm{ov}(u, v) \ge \max\{\mathrm{ov}(u, u^+), \mathrm{ov}(v^-, v)\}$, with overlap $\mathrm{ov}$ and distance $d$ as in
[overlap and distance graphs](overlap-and-distance-graphs-of-a-set-of-strings.md). Then

$$\mathrm{ov}(u, v) + \mathrm{ov}(v^-, u^+) \ge \mathrm{ov}(u, u^+) + \mathrm{ov}(v^-, v)
\quad\text{and}\quad d(u, v) + d(v^-, u^+) \le d(u, u^+) + d(v^-, v).$$

## Depends on

- [Overlap and distance graphs of a set of strings](overlap-and-distance-graphs-of-a-set-of-strings.md)

## Remarks

The source's claims beyond the statement above. Blum, Jiang, Li, Tromp and Yannakakis write that "The following lemma has
been proved in [15, 16]", references [15] and [16] being papers of Tarhio and Ukkonen and of Turner, and that "The
conditions in the above Lemma are also known as “Monge conditions” in the context of transportation problems [1, 3, 7]"
(Sec. 2, p. 6).

## Sources

- A. Blum, T. Jiang, M. Li, J. Tromp and M. Yannakakis, "Linear approximation of shortest superstrings", *J. ACM* 41 (1994), 630–647, <https://doi.org/10.1145/179812.179818>, read in the authors' preprint <https://www.cs.cmu.edu/~avrim/Papers/superstring.pdf> (page numbers of the preprint): Sec. 2, Lemma 7, p. 6.
