# The phylogenetic tree game of an unrooted binary phylogenetic tree

Let $T$ be an
unrooted binary phylogenetic tree on a finite set $X$ of taxa: a finite tree whose leaves, the
vertices of degree $1$, are labelled bijectively by $X$, and whose other vertices have degree $3$.
Give each edge $e$ of $T$ a real length $\alpha_e$. Removing an edge $e$ splits the taxa into two
sides: those whose leaves are closer to one endpoint of $e$ than to the other, and the rest. The
phylogenetic tree game of $T$ is the cooperative game on the players $X$ in which a coalition
$S \subseteq X$ has the worth $PD(S) = \sum_e \alpha_e$, summed over the edges $e$ for which $S$
contains taxa on both sides of $e$.

## Sources

- introduced here, for the phylogenetic tree game of Wicke and Fischer (2019), Section 2 (p. 2 of arXiv:1707.09908v2), which is defined there for positive edge lengths, with $PD(S)$ the total length of the smallest subtree connecting the taxa of $S$.
