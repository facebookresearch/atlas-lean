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

It matters here that a self-overlap is proper. For the eight words of length $8$ with one letter $b$ and seven letters $a$, a full self-overlap
of $8$ would exceed every overlap between distinct words, so MGREEDY would set all eight words aside and concatenate them (length $64$), while
$a^7ba^7$ of length $15$ contains them all, so $4\,\mathrm{OPT}(S) \le 60$.

The source's claims beyond the statement above. Blum, Jiang, Li, Tromp and Yannakakis trace the result,
in another form, to Theorem 1 of a 1963 paper of Hoffman (Sec. 3, p. 7). They also compare the superstring that MGREEDY returns with
that of their algorithm [Concat-Cycles](concatenating-the-opened-cycles-of-an-optimal-cycle-cover.md) (Sec. 3, p. 10). The comparison holds
when Concat-Cycles opens the cycles of the assignment $M$: then the string of MGREEDY is never longer, and it can be shorter, since MGREEDY
opens each cycle at the best place. For another optimal assignment it can fail. If $S = \{aba, aca\}$, all four overlaps are $1$, so the
two self-loops and the cycle through both strings have the same weight $4$. MGREEDY may then set both strings aside and return a string of
length $6$, while opening the cycle through both gives $abaca$, of length $5$.

## Sources

- A. Blum, T. Jiang, M. Li, J. Tromp and M. Yannakakis, "Linear approximation of shortest superstrings", *J. ACM* 41 (1994), 630–647, <https://doi.org/10.1145/179812.179818>, read in the authors' preprint <https://www.cs.cmu.edu/~avrim/Papers/superstring.pdf> (page numbers of the preprint): Sec. 2, Claim 1 and the discussion after it, p. 4; Sec. 3, Algorithm MGREEDY and Theorem 10 with its proof,
  pp. 9–10.
