# Split counts and Shapley values do not determine the topology of the tree

Call an
unrooted binary phylogenetic tree on a finite set $X$ of taxa a finite tree whose leaves, the
vertices of degree $1$, are labelled bijectively by $X$, and whose other vertices have degree $3$.
Removing an edge $k$ splits the taxa into two sides: those whose leaves are closer to one endpoint
of $k$ than to the other, and the rest. There are two such trees $T_1$ and $T_2$ on the same set
of $16$ taxa, with no graph isomorphism between them (labels ignored), and a bijection $\tau$ from
the edges of $T_1$ to those of $T_2$ such that $c_2(i, \tau(k)) = c_1(i, k)$ for every taxon $i$
and edge $k$ of $T_1$, where $c_j(i, k)$ is the number of taxa on the side of the edge $k$ of $T_j$
that contains $i$. Moreover, with $M_j[i, k] = (16 - c_j(i, k)) / (16\, c_j(i, k))$:

- $M_2[i, \tau(k)] = M_1[i, k]$ for every taxon $i$ and edge $k$ of $T_1$;
- a real vector $w$ indexed by the edges of $T_1$ satisfies $\sum_k M_1[i, k]\, w_k = 0$ for every
  taxon $i$ if and only if $w \circ \tau^{-1}$ satisfies the same equations with $M_2$;
- for every assignment of real lengths $\alpha$ to the edges of $T_1$, the Shapley values of the
  phylogenetic tree games of $T_1$ with the lengths $\alpha$ and of $T_2$ with the lengths
  $\alpha \circ \tau^{-1}$ agree at every taxon. The phylogenetic tree game of a tree with edge
  lengths gives a coalition $S$ the worth $PD(S)$, the sum of the lengths of the edges for which
  $S$ contains taxa on both sides, and the Shapley value of a taxon $i$ is
  $\sum_{S \ni i} \frac{(|S| - 1)!\,(16 - |S|)!}{16!} \bigl(PD(S) - PD(S \setminus \{i\})\bigr)$.

## Sources

- Wicke and Fischer (2019), Theorem 4 and Theorem 6 (pp. 6 and 10 of arXiv:1707.09908v2), proved there with the pair of trees that Remark 2 (p. 6) describes, for positive edge lengths, with $PD(S)$ the total length of the smallest subtree connecting the taxa of $S$; the proof that the two trees are not isomorphic, which the source takes as clear, and the statement for real edge lengths are derived here.
