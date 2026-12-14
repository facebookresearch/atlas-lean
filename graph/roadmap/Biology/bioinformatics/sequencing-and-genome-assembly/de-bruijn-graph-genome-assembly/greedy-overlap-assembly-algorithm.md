# Greedy overlap-assembly algorithm

For a nonempty collection $\mathcal R=\{r_1,\ldots,r_N\}$ of noiseless length-$L$ reads in the [circular shotgun sampling model](iid-circular-shotgun-sampling-model.md), a contig is a contiguous fragment formed by overlapping sequenced reads.

For strings $u$ and $v$, the overlap score $W(u,v)$ is the [largest overlap](../../../../ComputerScience/string-algorithms/shortest-common-superstring/string-overlap-and-merge/overlap.md) of $u$ and $v$: the length of the longest suffix of $u$ identical to a prefix of $v$.

The greedy algorithm is the following procedure.

1. Initialize the contigs as the given reads.
2. Find two contigs with largest overlap score, breaking ties arbitrarily, and [merge them along their overlap](../../../../ComputerScience/string-algorithms/shortest-common-superstring/string-overlap-and-merge/merge.md) into one contig.
3. Repeat Step 2 until only one contig remains.

## Depends on

- [I.i.d. circular shotgun sampling model](iid-circular-shotgun-sampling-model.md)
- [Largest overlap of two lists](../../../../ComputerScience/string-algorithms/shortest-common-superstring/string-overlap-and-merge/overlap.md)
- [Merge along the overlap](../../../../ComputerScience/string-algorithms/shortest-common-superstring/string-overlap-and-merge/merge.md)

## Proof depends on

None.

## Sources

- A. S. Motahari, G. Bresler and D. N. C. Tse, *Information theory of DNA shotgun sequencing*, IEEE Transactions on Information Theory 59 (2013), 6273–6289. <https://doi.org/10.1109/TIT.2013.2270273>
- Open copy: arXiv:1203.6233, Section 2, “I.i.d. DNA Model,” Section 2.3, “Coverage-limited regime,” “Greedy Algorithm” and noiseless overlap-score definition. <https://arxiv.org/abs/1203.6233>
