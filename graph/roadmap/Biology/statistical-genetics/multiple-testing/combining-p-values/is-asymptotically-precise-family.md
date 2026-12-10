# Asymptotically precise family of p-value merging functions

**Asymptotically precise family of p-value merging functions** (Vovk and Wang 2020,
Section 3.2). A family $(F_K)_{K \ge 2}$ of functions $F_K : [0, 1]^K \to \mathbb{R}$ is
asymptotically precise if $F_K$ is a merging function (`IsMergingFunction`) for every $K \ge 2$
and, for every $a \in (0, 1)$, the function $a \cdot F_K$ is not a merging function for all large
enough $K$ (eventually along `Filter.atTop`). The family is indexed by every $K \in \mathbb{N}$,
and the condition involves only its members with $K \ge 2$.
