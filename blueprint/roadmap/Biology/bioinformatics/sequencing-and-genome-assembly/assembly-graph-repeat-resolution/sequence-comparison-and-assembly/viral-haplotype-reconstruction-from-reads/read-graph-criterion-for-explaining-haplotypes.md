# Read-graph criterion for explaining haplotypes

This page concerns the read graph of a set of aligned reads from a viral population. It asks when the haplotypes that can be assembled from overlapping, agreeing reads account for every read.

Let $R$ be a set of aligned, error-corrected reads from a population of haplotypes of common length $n$. Two reads overlap if they are aligned to a common position and agree if they coincide on their overlap; a read is redundant if another read covers it completely and agrees with it. The read graph $G_R$ is the directed acyclic graph with a source $s$, a sink $t$, one vertex per irredundant read, an edge $r_1 \to r_2$ whenever $r_1$ starts before $r_2$, they agree on a nonempty overlap, and no other path from $r_1$ to $r_2$ exists, and edges from $s$ to reads starting at position $1$ and from reads ending at position $n$ to $t$. A haplotype is completely consistent with $R$ if it can be constructed from a subset of overlapping reads of $R$ that agree on their overlaps; every $s$–$t$ path of $G_R$ spells one. A set of haplotypes explains $R$ if every read of $R$ is a substring of one of them.

**Proposition.** If every vertex of $G_R$ lies on a directed $s$–$t$ path, the completely consistent haplotypes explain $R$ (every read is a substring of one of them).

## Depends on

None.

## Proof depends on

None.

## Remarks

The source states the Proposition as an equivalence: "The set of haplotypes completely consistent with a set of reads is an explaining set for these reads if, and only if, every vertex of the read graph lies on a directed path from the source to the sink" (Results, "Haplotype reconstruction"); this fails, see the Expansion.

## Expansion

The following is derived here, not stated in the source. An $s$–$t$ path spells a full-length sequence assembled from the reads on it: consecutive reads overlap and agree, and along the path both start and end positions increase, since a read inside its predecessor and agreeing with it would be redundant, so reads on the path that cover a common position agree there, and the sequence is completely consistent. When every vertex lies on such a path, every irredundant read lies in one of these haplotypes, and every redundant read lies in an irredundant read that agrees with it, since a read covering it and agreeing with it is strictly longer, so following such reads ends at an irredundant one; this gives the proposition. The converse of the Proposition fails. Take $n=3$, the alphabet $\{0,1\}$, positions from $1$, and the reads $X$ starting at $1$ with $00$, $W$ starting at $2$ with $00$ and $Y$ starting at $1$ with $001$. Then $X$ is redundant (inside $Y$, agreeing with it), $W$ is irredundant ($Y$ reads $01$ at positions $2$ and $3$), and the edges are $s\to Y$, $Y\to t$ and $W\to t$, with no edge from $Y$ to $W$, since they disagree at position $3$. The haplotype $000$ is constructed from $X$ and $W$, which overlap at position $2$ and agree, so the completely consistent haplotypes $000$ and $001$ explain the reads, but $W$ lies on no $s$–$t$ path. The converse also fails for the empty set of reads, which every set of haplotypes explains while $s$ and $t$ are not joined. Reading "completely consistent" as "containing every read of some $s$–$t$ path (each read at its aligned position)", and "explain" as containing each read at its aligned position, makes the Proposition an equivalence for a nonempty set of reads, each nonempty and aligned within positions $1$ to $n$. With "explain" read as containing each read as a substring anywhere, the equivalence fails: with $n = 3$, the read $Y$ starting at $1$ with $010$ and the read $W$ starting at $2$ with $01$, $W$ is irredundant, since $Y$ reads $10$ at positions $2$ and $3$, and lies on no $s$–$t$ path, while the haplotype $010$ of the one path $s \to Y \to t$ contains $01$ at positions $1$ and $2$.

## Sources

- Eriksson N, Pachter L, Mitsuya Y, Rhee SY, Wang C, Gharizadeh B, Ronaghi M, Shafer RW, Beerenwinkel N. Viral population estimation using pyrosequencing. *PLoS Computational Biology* 4:e1000074 (2008), Results, "Haplotype reconstruction", the Proposition. DOI <https://doi.org/10.1371/journal.pcbi.1000074>. PMCID PMC2323617.
