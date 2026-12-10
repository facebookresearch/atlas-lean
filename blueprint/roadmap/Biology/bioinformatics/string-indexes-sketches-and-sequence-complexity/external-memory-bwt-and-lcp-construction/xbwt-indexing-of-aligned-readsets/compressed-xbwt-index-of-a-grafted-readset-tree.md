# Compressed XBWT index of a grafted readset tree

This page asks how compactly the tree formed by grafting aligned reads onto an assembled genome can be stored while still supporting pattern search. Space is measured by the runs of the tree's eXtended Burrows–Wheeler Transform and by the number of reads.

**Setting.** Let $G$ be a string over a finite alphabet (an assembled genome) and let a readset consist of reads together with their alignment positions in $G$. Build an edge-labelled tree $T$ by taking the path spelling $G$ as a trunk and grafting (appending) each read as a path that starts at the trunk node of its aligned position. The eXtended Burrows–Wheeler Transform (XBWT) of a labelled tree lists, for the nodes sorted co-lexicographically by their upward path labels, the labels of their outgoing edges; a *run* is a maximal block of equal consecutive symbols. A pattern $P$ is a string over the same alphabet, $|P|$ is its length, and a vertex is reachable by a path labelled $P$ when it is the last vertex of a downward path of $T$ whose edge labels, read in order, spell $P$. A word is a machine word.

**Theorem.** Let $T$ have $n$ vertices, let $r$ be the number of runs in its XBWT and $t$ the number of reads. Then $T$ can be stored in $O(r + t)$ words so that, given a pattern $P$, all $k$ vertices reachable by paths labelled $P$ are reported in $O\big((|P| + k)\log\log n\big)$ time.

## Expansion

The corollary follows from a more general result for Wheeler graphs decomposable into $\upsilon$ edge-disjoint unary paths ($O(r + \upsilon)$ space, $O(|P| \log\log|G|)$ counting, $O(\log\log|G|)$ per reported vertex), applied with one path per read. In contrast, the Extended BWT indexes each read as a separate string and pays per-string overhead.

## Depends on

None.

## Proof depends on

None.

## Sources

- T. Gagie, G. Gourdel and G. Manzini, "Compressing and Indexing Aligned Readsets", 21st International Workshop on Algorithms in Bioinformatics (WABI 2021), LIPIcs 201 (2021), 13:1–13:21, <https://doi.org/10.4230/LIPIcs.WABI.2021.13>: Corollary 4 (p. 13:8).
