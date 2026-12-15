# Interleaved repeats below the shotgun read-length threshold

Consider the [i.i.d. circular shotgun sampling model](iid-circular-shotgun-sampling-model.md) with letter distribution $p$ and [Rényi entropy of order two](../../walks-and-path-covers-in-assembly-graphs/safe-walks-in-metagenomic-assembly/renyi-two.md) $H_2(p)>0$, where $\log$ denotes the natural logarithm. Fix

$$
0<\bar L<\frac{2}{H_2(p)}.
$$

As $G\to\infty$ with $L=\bar L\log G$, the random DNA sequence $s$ contains a pair of interleaved repeats of length $L$ with probability $1-o(1)$, where $o(1)\to 0$ as $G\to\infty$.

Here a pair of interleaved repeats of length $L$ consists of four starting positions $a<b<c<d$ in $\{1,\ldots,G\}$ such that the four length-$L$ circular substrings $s[a,a+L-1]$, $s[b,b+L-1]$, $s[c,c+L-1]$, $s[d,d+L-1]$ are pairwise disjoint (in circular index order) and satisfy

$$
s[a,a+L-1]=s[c,c+L-1],
\qquad
s[b,b+L-1]=s[d,d+L-1].
$$

## Depends on

- [I.i.d. circular shotgun sampling model](iid-circular-shotgun-sampling-model.md)
- [Rényi entropy of order two](../../walks-and-path-covers-in-assembly-graphs/safe-walks-in-metagenomic-assembly/renyi-two.md)

## Proof depends on

None.

## Expansion

- Prove that for $0<\bar L<2/H_2(p)$, an i.i.d. circular DNA sequence of length $G$ contains a pair of interleaved repeats of length $L=\bar L\log G$ with probability $1-o(1)$ as $G\to\infty$ (stated without proof in Motahari, Bresler and Tse 2013, arXiv:1203.6233, Section 2.2, citing Arratia, Martin, Reinert and Waterman 1996, *J. Comput. Biol.* 3, 425–463, Theorem 7).

## Sources

- A. S. Motahari, G. Bresler and D. N. C. Tse, *Information theory of DNA shotgun sequencing*, IEEE Transactions on Information Theory 59 (2013), 6273–6289. <https://doi.org/10.1109/TIT.2013.2270273>
- Open copy: arXiv:1203.6233, Section 2.2, Lemma 2 and Figure 4. <https://arxiv.org/abs/1203.6233>
