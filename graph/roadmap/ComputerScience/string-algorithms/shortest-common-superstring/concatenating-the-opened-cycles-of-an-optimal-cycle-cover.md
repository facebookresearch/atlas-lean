# Concatenating the opened cycles of an optimal cycle cover

Let $S$ be a finite nonempty substring-free set of nonempty strings with distance graph $G_S$
([overlap and distance graphs](overlap-and-distance-graphs-of-a-set-of-strings.md)). The algorithm Concat-Cycles finds an
optimal assignment $C = \{c_1, \dots, c_p\}$ of $G_S$; opens each cycle $c_i = i_1 \to \cdots \to i_r \to i_1$, at an
arbitrarily chosen vertex $i_1$, into the string

$$\tilde s_i = \mathrm{pref}(s_{i_1}, s_{i_2}) \cdots \mathrm{pref}(s_{i_{r-1}}, s_{i_r})\, s_{i_r},$$

the shortest string in which $s_{i_1}, \dots, s_{i_r}$ appear in this order; and outputs the concatenation $\tilde s$ of
$\tilde s_1, \dots, \tilde s_p$. Then $\tilde s$ is a common superstring of $S$ and

$$|\tilde s| \le 4 \cdot \mathrm{OPT}(S).$$

## Depends on

- [Overlap and distance graphs of a set of strings](overlap-and-distance-graphs-of-a-set-of-strings.md)

## Proof depends on

- [Minimum cycle cover weight is at most the shortest superstring length](minimum-cycle-cover-weight-is-at-most-the-shortest-superstring-length.md):
  $\sum_i w(c_i) = \mathrm{CYC}(G_S) \le \mathrm{OPT}(S)$
- [Overlap between strings in different cycles of an optimal cycle cover](overlap-between-strings-in-different-cycles-of-an-optimal-cycle-cover.md):
  the second lower bound $\mathrm{OPT}(S) \ge \sum_i (l_i - 2 w(c_i))$, with $l_i$ the length of the longest string in $c_i$

## Sources

- A. Blum, T. Jiang, M. Li, J. Tromp and M. Yannakakis, "Linear approximation of shortest superstrings", *J. ACM* 41 (1994), 630–647, <https://doi.org/10.1145/179812.179818>, read in the authors' preprint <https://www.cs.cmu.edu/~avrim/Papers/superstring.pdf> (page numbers of the preprint): Sec. 2, the superstring $\langle s_{i_1}, \dots, s_{i_r}\rangle$, p. 4, and Claim 4, p. 6; Sec. 3, Algorithm
  Concat-Cycles, p. 7, and Theorem 8 with its proof, p. 8.
