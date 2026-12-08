# Smallest genome set query A2 is NP-hard

Reads come from reference genomes, and one may ask only which genomes are present. This means the smallest set of genomes that accounts for every unique and doubly-unique substring seen in the reads, with no coverage terms. This page answers how hard that combinatorial question is.

Let $S = \{s_1,\dots,s_m\}$ be reference genomes and $L$ the read length. A substring of $s_i$ is *unique* if it occurs in no other genome and *doubly-unique* if it occurs in exactly one other genome $s_j$; a *shortest* one contains no proper substring with the same property. A genome *contains* a substring when the substring occurs in it, so one genome contains a unique substring and exactly two genomes contain a doubly-unique substring. A substring is *seen in the reads* when it occurs in some read of the query.

A *hitting-set problem* has a universe of items and a family of subsets of that universe. It asks for a smallest set of items that has at least one item in every subset. Here the items are the genomes, and each seen substring gives the set of genomes that contain it. *Vertex cover* asks for a smallest set of vertices of a graph that has at least one endpoint of every edge. This is the hitting-set problem in which each set is the two endpoints of an edge.

**Theorem.** Asking only for the smallest set of genomes that contains every unique and doubly-unique substring seen in the reads is a hitting-set problem whose sets have at most two elements; it is NP-hard because it contains vertex cover.

## Depends on

None.

## Proof depends on

- [VERTEX-COVER (exact size $k$) is NP-hard](../../../../../../TheoryOfComputation/np-completeness/graph-covering-and-domination/clique-independent-set-and-vertex-cover/part-08/vertex-cover-dec-np-hard.md)

## Sources

- K. Zhu, A. A. Schäffer, W. Robinson, J. Xu, E. Ruppin, A. F. Ergun, Y. Ye and S. C. Sahinalp, "Strain level microbial detection and quantification with applications to single cell metagenomics", Nature Communications 13 (2022), 6430, <https://doi.org/10.1038/s41467-022-33869-7>, PMCID PMC9616933. Methods, discussion of query types $A_2$ and $A_3$ (computing $A_2$ via the hitting set problem, with at most two items per set, NP-hard by vertex cover).
