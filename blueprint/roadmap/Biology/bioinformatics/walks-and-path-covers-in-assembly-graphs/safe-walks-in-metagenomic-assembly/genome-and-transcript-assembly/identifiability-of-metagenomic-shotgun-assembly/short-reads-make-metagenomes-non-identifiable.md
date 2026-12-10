# Short reads make metagenomes non-identifiable

This page asks how short shotgun reads can be before a random collection of at least two independent genomes with i.i.d. symbols fails, with probability tending to one, to be determined by its multiset of reads. The genome length grows, and the number of genomes may grow with it.

**Model.** A metagenomic sample consists of $M$ genomes $X^1,\dots,X^M\in\mathcal A^N$ over a finite alphabet $\mathcal A$, genome $m$ having i.i.d. symbols with law $p^m$, and the genomes are generated independently of each other. For a read length $1\le L\le N$, shotgun sequencing gives the multiset $\mathcal R(X)$ of all length-$L$ substrings (reads) of all genomes (with start index running from $1$ to $N-L+1$). The collection is **identifiable** (event $I$) if no other collection of genomes, up to relabeling, has the same read multiset. For two laws $p,p'$ on $\mathcal A$ define $F(p,p')=-\log\sum_ap(a)p'(a)$.

A sequence of problems $(M_n,N_n,L_n,P_n)$, $n=1,2,\dots$, takes reads of length $L_n$ from $M_n$ genomes of length $N_n$. In problem $n$, genome $m$ has i.i.d. symbols with law $p_n^m$, where $P_n=(p_n^1,\dots,p_n^{M_n})$, and $I_n$ is the identifiability event of that problem.

**Theorem.** Consider a sequence of problems $(M_n,N_n,L_n,P_n)$. Suppose $M_n\ge2$, $N_n\to\infty$, $\log(M_n)/N_n\to0$, there exist $F_*, F^* \in (0, \infty)$ such that $F_* \le F(p_n^m, p_n^{m'}) \le F^*$ for all $n$ and all pairs $1 \le m, m' \le M_n$, and there is $\delta\in(0,1)$ with $L_n\le\delta N_n$ for all large $n$. With $C=\min\{1/F^*,\ 1/(2F^*-F_*)\}$, if for some $\epsilon>0$
$$L_n\le C(1-\epsilon)\log(M_nN_n)$$
for all large $n$, then $\mathbb P(I_n)\to0$.

## Expansion

Ambiguity in reconstruction comes from long repeated substrings, within one genome or shared between genomes, that let pieces be reassembled in more than one way. Below this threshold, repeat configurations that make two different collections share the same read multiset occur with probability tending to one.

## Sources

- Marlee Herring, "A probabilistic analysis of shotgun sequencing for metagenomics", arXiv:2201.05029 (2022), Section 2.3, Theorem 2, <https://doi.org/10.48550/arXiv.2201.05029>.
