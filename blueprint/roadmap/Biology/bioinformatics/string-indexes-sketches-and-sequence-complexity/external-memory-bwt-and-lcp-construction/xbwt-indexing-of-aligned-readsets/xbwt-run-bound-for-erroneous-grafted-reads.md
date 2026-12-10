# XBWT run bound for erroneous grafted reads

This page asks how many extra runs the eXtended Burrows–Wheeler Transform of a genome-plus-reads tree gains when the grafted reads may contain insertions, deletions or substitutions relative to the genome they are aligned to.

**Setting.** Let $G$ be a string over a finite alphabet (an assembled genome) and let a readset consist of reads together with their alignment positions in $G$. Build an edge-labelled tree $T$ by taking the path spelling $G$ as a trunk and grafting (appending) each read as a path that starts at the trunk node of its aligned position. The eXtended Burrows–Wheeler Transform (XBWT) of a labelled tree lists, for the nodes sorted co-lexicographically by their upward path labels, the labels of their outgoing edges; a *run* is a maximal block of equal consecutive symbols. The *exact case* is the tree built in the same way when every grafted read equals the substring of $G$ at its aligned position.

**Theorem.** Suppose grafted reads may differ from $G$ by insertions, deletions or substitutions, and let $\delta$ be the average distance from a read's *first* difference to its *end*. Then the XBWT of $T$ has at most $2\delta$ additional runs per read compared with the exact case.

## Expansion

After a read's first difference its nodes get contexts not on the trunk, and each of the at most $\delta$ such nodes on average can split a run in two places.

## Depends on

- [XBWT runs for exact reads grafted onto a genome](xbwt-runs-for-exact-reads-grafted-onto-a-genome.md)

## Proof depends on

- [XBWT runs for exact reads grafted onto a genome](xbwt-runs-for-exact-reads-grafted-onto-a-genome.md)

## Sources

- T. Gagie, G. Gourdel and G. Manzini, "Compressing and Indexing Aligned Readsets", 21st International Workshop on Algorithms in Bioinformatics (WABI 2021), LIPIcs 201 (2021), 13:1–13:21, <https://doi.org/10.4230/LIPIcs.WABI.2021.13>: Theorem 2 (p. 13:8).
