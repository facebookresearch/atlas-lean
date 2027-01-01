# Monge inequality for string overlaps

Let $u, u^+, v^-, v$ be nonempty strings, not necessarily different, such that
$\mathrm{ov}(u, v) \ge \max\{\mathrm{ov}(u, u^+), \mathrm{ov}(v^-, v)\}$, with overlap $\mathrm{ov}$ and distance $d$ as in
[overlap and distance graphs](overlap-and-distance-graphs-of-a-set-of-strings.md). Then

$$
\mathrm{ov}(u, v) + \mathrm{ov}(v^-, u^+) \ge \mathrm{ov}(u, u^+) + \mathrm{ov}(v^-, v)
\quad\text{and}\quad d(u, v) + d(v^-, u^+) \le d(u, u^+) + d(v^-, v).
$$

For two strings one of which is empty, let the overlap be $0$ and the distance the length of the first string. With this convention both
inequalities also hold when some of the four strings are empty: then $\mathrm{ov}(u, u^+)$ or $\mathrm{ov}(v^-, v)$ is $0$, and the
other one is at most $\mathrm{ov}(u, v)$ by hypothesis.

## Depends on

- [Overlap and distance graphs of a set of strings](overlap-and-distance-graphs-of-a-set-of-strings.md)

## Remarks

The source's claims beyond the statement above. Blum, Jiang, Li, Tromp and Yannakakis credit the lemma to
Tarhio and Ukkonen and to Turner, and point out that its hypotheses are known as Monge conditions for transportation
problems (Sec. 2, p. 6).

## Sources

- A. Blum, T. Jiang, M. Li, J. Tromp and M. Yannakakis, "Linear approximation of shortest superstrings", *J. ACM* 41 (1994), 630–647, <https://doi.org/10.1145/179812.179818>, read in the authors' preprint <https://www.cs.cmu.edu/~avrim/Papers/superstring.pdf> (page numbers of the preprint): Sec. 2, Lemma 7, p. 6.
