# The Shapley value of the phylogenetic tree game is linear in the edge lengths

Let $T$ be
an unrooted binary phylogenetic tree on a finite set $X$ of $n$ taxa: a finite tree whose leaves,
the vertices of degree $1$, are labelled bijectively by $X$, and whose other vertices have degree
$3$. Give each edge $k$ a real length $\alpha_k$. Removing an edge $k$ splits the taxa into two
sides: those whose leaves are closer to one endpoint of $k$ than to the other, and the rest. For
$S \subseteq X$ let $PD(S)$ be the sum of the lengths of the edges $k$ for which $S$ contains
taxa on both sides of $k$, and let

$$SV_i = \sum_{S \subseteq X,\ i \in S} \frac{(|S| - 1)!\,(n - |S|)!}{n!}
  \bigl(PD(S) - PD(S \setminus \{i\})\bigr)$$

be the Shapley value of the taxon $i$ in the game with the worths $PD$. Then for every taxon $i$

$$SV_i = \sum_k \frac{f(i, k)}{n\, c(i, k)}\, \alpha_k,$$

summed over the edges $k$ of $T$, where the split count $c(i, k)$ is the number of taxa on the
side of $k$ that contains $i$ and $f(i, k) = n - c(i, k)$.

## Sources

- Wicke and Fischer (2019), Theorem 1 (p. 4 of arXiv:1707.09908v2), who credit it to Haake, Kashiwada and Su (2008), for positive edge lengths, with $PD(S)$ the total length of the smallest subtree connecting the taxa of $S$; the statement for real edge lengths, with $PD$ as above, is derived here.
