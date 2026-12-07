# Junction substrings match non-branching paths

This page concerns de Bruijn graphs built from complete genomes. It asks which data about the input strings are enough to describe the compacted de Bruijn graph, so that the compacted graph can be built without first building the ordinary graph.

**Setting.** For a string $s$ and integer $k$, the de Bruijn graph $G(s,k)$ has the $k$-mers of $s$ as vertices and an edge $u\to v$ whenever some $(k+1)$-mer of $s$ has prefix $u$ and suffix $v$; for a collection $S=\{s_1,\dots,s_n\}$ of complete genomes, $G(S,k)=\bigcup_iG(s_i,k)$. A vertex is a *bifurcation* if it has more than one incoming or more than one outgoing edge, a *sentinel* if it is the first or last $k$-mer of an input string, and a *junction* if it is either. A *non-branching path* is a path $u\rightsquigarrow v$ whose only junction vertices are possibly $u$ and $v$, and it is *maximal* if it cannot be extended by adding an edge. The *compacted* de Bruijn graph replaces every maximal non-branching path by a single edge. The set $J(S,k)$ is the set of positions $i$ in the strings of $S$ such that the $k$-mer that starts at position $i$ is a junction.

**Lemma.** Let $P$ be the set of maximal non-branching paths of $G(s,k)$ and $T$ the set of substrings of $s$ that start and end with a junction $k$-mer and contain no junction in between. Then there is a bijection $g:T\to P$. Hence the compacted graph is determined by the set $J(S,k)$ of string positions at which junction $k$-mers occur.

## Expansion

In a de Bruijn graph built from complete strings, every non-junction $k$-mer has exactly one predecessor and one successor, and consecutive $k$-mers of the input are joined by edges; so a maximal non-branching path is exactly a run of consecutive positions between two junction occurrences, giving the bijection.

## Depends on

- [The k-mers of a string](../kmers.md)

## Proof depends on

None.

## Sources

- Ilia Minkin, Son Pham, Paul Medvedev, "TwoPaCo: An efficient algorithm to build the compacted de Bruijn graph from many complete genomes", arXiv:1602.05856: Section 3, Observation 1. <https://doi.org/10.48550/arXiv.1602.05856>
