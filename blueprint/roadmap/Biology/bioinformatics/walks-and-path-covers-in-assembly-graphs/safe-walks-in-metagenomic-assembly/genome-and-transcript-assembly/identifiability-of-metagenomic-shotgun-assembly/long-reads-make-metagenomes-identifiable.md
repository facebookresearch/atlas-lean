# Long reads make metagenomes identifiable

This page asks how long shotgun reads must be for a random collection of independent genomes with i.i.d. symbols to be determined by its multiset of reads, with probability tending to one. The genome length grows, and the number of genomes may grow with it.

**Model.** A metagenomic sample consists of $M$ genomes $X^1,\dots,X^M\in\mathcal A^N$ over a finite alphabet $\mathcal A$, genome $m$ having i.i.d. symbols with law $p^m$, and the genomes are generated independently of each other. For a read length $1\le L\le N$, shotgun sequencing gives the multiset $\mathcal R(X)$ of all length-$L$ substrings (reads) of all genomes (with start index running from $1$ to $N-L+1$). The collection is **identifiable** (event $I$) if no other collection of genomes, up to relabeling, has the same read multiset. For a law $p$ define the Rényi entropy of order two $H_2(p)=-\log\sum_ap(a)^2$.

A sequence of problems $(M_n,N_n,L_n,P_n)$, $n=1,2,\dots$, takes reads of length $L_n$ from $M_n$ genomes of length $N_n$. In problem $n$, genome $m$ has i.i.d. symbols with law $p_n^m$, where $P_n=(p_n^1,\dots,p_n^{M_n})$, and $I_n$ is the identifiability event of that problem.

**Theorem.** Consider a sequence of problems $(M_n,N_n,L_n,P_n)$ with $1\le L_n\le N_n$, $N_n\to\infty$, and $H_2(p_n^m)\ge H_*$ for all $n$ and all genomes $1\le m\le M_n$, for a constant $H_*>0$. If for some $\epsilon>0$
$$L_n\ge\frac{2(1+\epsilon)}{H_*}\log(M_nN_n)$$
for all large $n$, then $\mathbb P(I_n)\to1$.

## Expansion

Ambiguity in reconstruction comes from long repeated substrings, within one genome or shared between genomes, that let pieces be reassembled in more than one way. Above this threshold, long repeats are absent with high probability, so the read multiset determines the collection. The source also remarks, without stating it as a theorem, that greedy merging of maximal overlaps then recovers each genome; that remark is not part of the result on this page.

## Sources

- Marlee Herring, "A probabilistic analysis of shotgun sequencing for metagenomics", arXiv:2201.05029 (2022), Section 2.2, Theorem 1, <https://doi.org/10.48550/arXiv.2201.05029>.
