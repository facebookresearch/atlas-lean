# XBWT runs for exact reads grafted onto a genome

This page counts the runs in the eXtended Burrows–Wheeler Transform of the tree obtained by grafting error-free aligned reads onto the path that spells an assembled genome. It compares that count with the runs of the Burrows–Wheeler transform of the reversed genome.

**Setting.** Let $G$ be a string over a finite alphabet (an assembled genome) and let a readset consist of substrings of $G$ together with their alignment positions. Build an edge-labelled tree $T$ by taking the path spelling $G$ as a trunk and grafting (appending) each read as a path that starts at the trunk node of its aligned position, so that, for reads that match $G$ exactly, all edges at the same depth carry the same label. The eXtended Burrows–Wheeler Transform (XBWT) of a labelled tree lists, for the nodes sorted co-lexicographically by their upward path labels, the labels of their outgoing edges; a *run* is a maximal block of equal consecutive symbols. The reverse of $G$ is $G$ read from its last symbol to its first. The Burrows–Wheeler transform of a string $S$ is formed by appending to $S$ an end-of-string symbol $\bot$, smaller than every other symbol, sorting the suffixes of $S\bot$ lexicographically, and listing for each suffix the symbol that cyclically precedes it.

**Theorem.** If every grafted read equals the substring of $G$ at its aligned position, then the XBWT of $T$ has exactly as many runs as the Burrows–Wheeler transform of the reverse of $G$ with its end-of-string symbol $\bot$ deleted.

## Remarks

Gagie, Gourdel and Manzini state this theorem as "the XBWT of the tree has the same number of runs as the BWT of the reverse of the string" (Theorem 1, p. 13:7). Their proof, on the same page, obtains the XBWT "by replacing each symbol in the BWT, except the &#36;, by a run of the same symbol". Read with the end-of-string symbol kept, as on the Burrows–Wheeler transform page, Theorem 1's count is off by one or two; see the Expansion.

## Expansion

Exact reads introduce no new contexts: a node of a grafted read and the trunk node at the same depth have the same upward label up to the graft point, so they sort next to each other and carry the same outgoing label, adding no run boundary.

Derived here, not stated in the source: with its end-of-string symbol kept, the transform has one or two runs more than the XBWT. That symbol occurs once and forms a run of its own, and deleting it also merges its two neighbours when they are equal. For $G = (1, 1, 0)$, the reverse of $G$ is $(0, 1, 1)$, its transform is $(1, \bot, 1, 0)$, with $4$ runs, and the XBWT of the trunk alone is $(1, 1, 0)$, with $2$ runs.

## Depends on

- [Burrows–Wheeler transform](../../../../../ComputerScience/string-algorithms/burrows-wheeler-transform-and-fm-index/bwt.md)

## Proof depends on

- [Burrows–Wheeler transform](../../../../../ComputerScience/string-algorithms/burrows-wheeler-transform-and-fm-index/bwt.md)

## Sources

- T. Gagie, G. Gourdel and G. Manzini, "Compressing and Indexing Aligned Readsets", 21st International Workshop on Algorithms in Bioinformatics (WABI 2021), LIPIcs 201 (2021), 13:1–13:21, <https://doi.org/10.4230/LIPIcs.WABI.2021.13>: Theorem 1 and its proof (p. 13:7).
