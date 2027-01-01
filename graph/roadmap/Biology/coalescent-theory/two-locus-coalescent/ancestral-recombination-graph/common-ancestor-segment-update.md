# Common-ancestor update of ancestral segments

At backward time $t$, merge two distinct extant ancestors $a,b\in P$, assuming that their node labels differ at every site they both carry. Each portion of a segment of $a$ or $b$ not covered by the other ancestor is carried over with its original node label, as a separate segment for each maximal nonempty interval of that portion. For each nonempty intersection $[\ell,r)$ of a segment from $a$ with a segment from $b$, write the two node labels in increasing order as $u<v$. Emit one binary coalescence record $(\ell,r,w,(u,v),t)$, assigning parent $w$ to both children at time $t$ throughout the intersection. Use the same fresh label $w$ for all intersections of this merge, and advance the next unused label once if any records are emitted. Within each intersection, retain the new label $w$ only on the sites carried by some ancestor in $P\setminus\{a,b\}$, as one segment per maximal nonempty interval of such sites. On the remaining sites the merge has reached the most recent common ancestor: keep the record but no active segment. The merged ancestor consists of all carried-over overhang segments together with all retained intersection segments. Remove $a$ and $b$ from $P$ and insert the merged ancestor if and only if it is nonempty.

## Depends on

- [Ancestral segment state in Hudson’s algorithm](ancestral-segment-state.md)

## Proof depends on

None.

## Sources

- J. Kelleher, A. M. Etheridge and G. McVean, “Efficient Coalescent Simulation and Genealogical Analysis for Large Sample Sizes,” PLoS Computational Biology 12 (2016), e1004842, doi:10.1371/journal.pcbi.1004842, “Hudson’s algorithm with sparse trees,” pp. 5–6, and “Generating trees,” p. 12.
