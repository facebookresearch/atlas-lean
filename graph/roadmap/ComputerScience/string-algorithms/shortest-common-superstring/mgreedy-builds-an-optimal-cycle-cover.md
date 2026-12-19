# MGREEDY builds an optimal cycle cover

Let $S$ be a finite nonempty substring-free set of nonempty strings with distance graph $G_S$ and overlap graph
([overlap and distance graphs](overlap-and-distance-graphs-of-a-set-of-strings.md)). The algorithm
[MGREEDY](shortest-superstring-greedy/mgreedy-reaches.md) repeatedly chooses strings $s, t$ of its current set, not necessarily distinct, with
$\mathrm{ov}(s, t)$ maximum, ties broken arbitrarily; if $s \ne t$ it replaces them with their merge, and if $s = t$ it
removes $s$ and sets it aside. Each choice of $s$ and $t$ selects the edge of the overlap graph from the last input string of
$s$ to the first input string of $t$, and the selected edges form an assignment $M$ of $G_S$, the assignment created by
MGREEDY. Then $M$ is an optimal assignment: its weight in $G_S$ is $\mathrm{CYC}(G_S)$, equivalently its total overlap is
maximum among all assignments.

## Depends on

- [Overlap and distance graphs of a set of strings](overlap-and-distance-graphs-of-a-set-of-strings.md)
- [MGreedy Reaches](shortest-superstring-greedy/mgreedy-reaches.md)

## Proof depends on

- [Monge inequality for string overlaps](monge-inequality-for-string-overlaps.md): the exchange of two edges of a
  maximum-overlap assignment that an edge of $M$ dominates

## Remarks

The source's claims beyond the statement above. Blum, Jiang, Li, Tromp and Yannakakis note: "This result can also be found
(in a somewhat different form) as Theorem 1 in Hoffman's 1963 paper [7]" (Sec. 3, p. 7), and after the proof: "Since
algorithm MGREEDY finds an optimal assignment, the string it produces is no longer than the string produced by algorithm
Concat-Cycles. (In fact, it could be shorter since it breaks each cycle in the optimum position.)" (Sec. 3, p. 10).

## Sources

- A. Blum, T. Jiang, M. Li, J. Tromp and M. Yannakakis, "Linear approximation of shortest superstrings", *J. ACM* 41 (1994), 630–647, <https://doi.org/10.1145/179812.179818>, read in the authors' preprint <https://www.cs.cmu.edu/~avrim/Papers/superstring.pdf> (page numbers of the preprint): Sec. 2, Claim 1 and the discussion after it, p. 4; Sec. 3, Algorithm MGREEDY and Theorem 10 with its proof,
  pp. 9–10.
