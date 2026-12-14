# The AS code of an alternative splicing event

The *AS code* names the structure of an alternative splicing event between two transcripts. For an alternative splicing event, the code writes, for each transcript, the numbers and type symbols of the sites that transcript uses. The source numbers the variable sites of the event in the order of their genomic position from 5′ to 3′, after inverting the coordinates of sites on the negative strand (see Remarks). The definition below numbers the sites of a list in list order, so it gives the source's numbering when the list is the event's variable sites in that order.

**Sites.** A *site* $s$ is an exon boundary of an annotated transcript, given as a pair of an integer genomic position $\mathrm{pos}(s)$ and a type $\mathrm{type}(s)$, one of transcription start site (TSS, $\sigma$), splice donor ($\delta$), splice acceptor ($\alpha$) and polyadenylation site (PAS, $\omega$). Two sites are equal when their positions are equal and their types are equal. A transcript is a finite list of sites, and a site is used by a transcript when it occurs in that list.

**Definition.** Let $S$ and $T$ be transcripts and let $r = (s_1, \dots, s_g)$, with $g \ge 0$, be a finite list of sites.

1. For a transcript $X$, the *numbered sites* of $X$ in $r$ are the pairs $(i, \mathrm{type}(s_i))$ over the indices $1 \le i \le g$ such that $X$ uses $s_i$, in increasing order of $i$.
2. The *structure string* of $X$ in $r$ is the one-character string `0` when $X$ has no numbered site in $r$. Otherwise it is the concatenation, over the numbered sites $(i, t)$ of $X$ in order, of the decimal numeral of $i$ followed by the symbol of $t$: `[` for a TSS, `^` for a donor, `-` for an acceptor and `]` for a PAS.
3. Let $f_X$ be the index $i$ of the first numbered site of $X$ in $r$, and $f_X = 0$ when $X$ has none. With $A$ the structure string of $S$ and $B$ that of $T$, the *AS code* of $S$, $T$ and $r$ is $A$, then a comma, then $B$, when $f_S \le f_T$, and $B$, then a comma, then $A$, otherwise.

A code is a string of characters: the code written `0,1-2^` is the six characters `0`, `,`, `1`, `-`, `2`, `^`.

The definition takes any lists. It does not require $r$ to be an alternative splicing event of $S$ and $T$, its positions to increase or its sites to be distinct: an index whose site both transcripts use is numbered in both structure strings, and one whose site neither uses in neither. When $f_S = f_T$, the structure string of $S$ comes first. When $g = 0$, or neither transcript uses a site of $r$, both structure strings are `0` and the code is `0,0`. A structure string `0` comes before any other, since every other one has $f_X \ge 1$.

## Remarks

The source's claims beyond the statement above.

> A transcript can be described by a sequence of sites, $S=\langle s_i^j\rangle_{i=1}^n$ ordered by their genomic positions $pos(s_i^j) < pos(s_{i+1}^j)$ $\forall 1 \le i < n$. A locus $C=\{S^j\}_{j=1}^k$ comprises $k \ge 1$ transcripts that align to a common genomic region (see Materials and Methods, Figure 2). [...] we adapted the subsequent analyzes to the exclusive comparison of transcript pairs $\{S^t,S^u\} \subseteq C$ in order to make our results comparable with previous reports.

— Sammeth, Foissac and Guigó, Results, Definition 1 (Site), the paragraph after the definition.

> Comparing the exon–intron structure of two transcripts $\{S^t,S^u\}$, variable sites can be distinguished from sites that are used in both transcripts (“common sites”). A site $s$ is said “variable” with respect to $\{S^t,S^u\}$, if one and only one of the transcripts exhibits an exon boundary aligning at the genomic position $pos(s)$, that is $|\{S^t,S^u\} \cap transcript(s)| = 1$, where $|X|$ is the cardinality (the number of elements) of set $X$.

— Sammeth, Foissac and Guigó, Results, Definition 2 (Variable Site).

> an alternative splice site $s$ is a variable site (Definition 2) that (i) is a splice site $type(s) \in \{\alpha,\delta\}$, and (ii) is contained within the common genomic region of both transcripts, i.e., $pos(s_1^t) \le pos(s) \le pos(s_n^t)$ and $pos(s_1^u) \le pos(s) \le pos(s_m^u)$.

— Sammeth, Foissac and Guigó, Results, Definition 3 (Alternative Splice Site).

> By this, Definition 4 delimits AS events as $g$ consecutive variable sites—with at least one alternative splice site—between common sites $(s_b^{t,u},s_e^{t,u})$ of both transcripts $S^t$ and $S^u$. [...] Note that we create a virtual site upstream and downstream of each locus $C$ that acts as the first and last site of all $k$ transcripts in $C$ (see Materials and Methods).

— Sammeth, Foissac and Guigó, Results, "A General Definition of AS Event", after Definition 4.

> first, all the variable sites of an AS event (see Definition 4) are considered in the order of their genomic position from 5′ to 3′.

— Sammeth, Foissac and Guigó, Results, "A Flexible Code for Alternative Splicing Events".

> To ensure that the sites of a transcript $s_i \in S^t$ preserve the usual 5′→3′ directionality in the order given by $pos(s_i)$, we artificially invert the genomic coordinates of sites that align to the negative strand.

— Sammeth, Foissac and Guigó, Materials and Methods, "A Graph Theoretical Approach To Extract Pairwise AS Events".

> Using this notation, AS events with identical codes are *structurally equivalent*, e.g., all exon skipping or all alternative donor events. Moreover, a specific AS code can always be defined for any splicing variation, which guarantees the exhaustiveness of the notation system.

— Sammeth, Foissac and Guigó, Results, "A Flexible Code for Alternative Splicing Events".

[AS events are the variable runs between consecutive common sites](../is-asevent-iff-of-pairwise.md) characterises the alternative splicing events of two transcripts whose positions strictly increase. [Complete invariant of the relative structure of an alternative splicing event](../as-code-eq-as-code-iff.md) states, for an alternative splicing event $r_1$ of transcripts $S_1$ and $T_1$ and an alternative splicing event $r_2$ of transcripts $S_2$ and $T_2$, that the code of $S_1$, $T_1$ and $r_1$ equals the code of $S_2$, $T_2$ and $r_2$ exactly when $r_1$ and $r_2$ have the same list of site types and the list recording, for each site of $r_1$ in order, whether $S_1$ uses it equals the list recording, for each site of $r_2$ in order, whether $S_2$ uses it, or the one recording whether $T_2$ uses it.

## Sources

- M. Sammeth, S. Foissac and R. Guigó, *A general definition and nomenclature for alternative splicing events*, PLoS Computational Biology 4(8): e1000147 (2008). <https://doi.org/10.1371/journal.pcbi.1000147> (PMCID: PMC2467475). Results: Definition 1 (Site) and "A Flexible Code for Alternative Splicing Events"; Materials and Methods, "A Graph Theoretical Approach To Extract Pairwise AS Events".
