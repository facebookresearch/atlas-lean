# Minimal reducing sequence is a CPS of size n+r-1

This page is about sequences of ordered pairs of leaves that reduce a rooted phylogenetic network to a single leaf. It asks what form a shortest such sequence has, and how its length relates to the number of leaves and the reticulation number of the network.

**Setting.** A (rooted) phylogenetic network on a finite taxon set $X$ is a directed acyclic multigraph with a root of out-degree $1$, leaves of in-degree $1$ bijectively labelled by $X$, tree nodes (in-degree $1$, out-degree $\ge 2$) and reticulations (in-degree $\ge 2$, out-degree $1$). For a network $N$, $n$ is its number of leaves, and its *reticulation number* $r$ is the sum, over all reticulations, of the in-degree minus one. An ordered pair of leaves $(x,y)$ with parents $p_x,p_y$ is a *cherry* if $p_x=p_y$ and a *reticulated cherry* if $p_x$ is a reticulation, $p_y$ is a tree node and $p_y$ is a parent of $p_x$. *Reducing* $(x,y)$ deletes $x$ (cherry) or the reticulation edge $p_y p_x$ (reticulated cherry), then suppresses degree-$2$ nodes; it does nothing if $(x,y)$ is neither. A sequence $S$ of ordered pairs *reduces* $N$ if applying its pairs in order leaves a single leaf below the root, and $|S|$ is the number of pairs in $S$. A *cherry-picking sequence* (CPS) is a sequence of ordered pairs of distinct taxa in which the second coordinate of every pair occurs as a first coordinate later in the sequence, or is the second coordinate of the last pair.

**Lemma.** If $S$ is a shortest sequence of ordered pairs that reduces a network $N$ with $n$ leaves and reticulation number $r$, then $S$ is a CPS and $|S| = n + r - 1$.

## Expansion

A cherry reduction removes one leaf and a reticulated-cherry reduction removes one reticulation edge, so any reducing sequence needs at least $n-1$ cherry steps and $r$ reticulated-cherry steps. A minimal one uses exactly these, and every useless pair can be deleted, which forces the CPS shape.

## Sources

- R. Janssen and Y. Murakami, *On cherry-picking and network containment*, arXiv:1812.08065 (2018). <https://doi.org/10.48550/arXiv.1812.08065> Lemma 4 (Section 3.1). Published version: Theoretical Computer Science 856 (2021) 121–150, <https://doi.org/10.1016/j.tcs.2020.12.031>.
