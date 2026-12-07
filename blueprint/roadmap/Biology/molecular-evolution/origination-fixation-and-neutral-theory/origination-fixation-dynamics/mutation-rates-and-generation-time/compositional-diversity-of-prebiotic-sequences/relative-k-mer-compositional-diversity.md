# Relative k-mer compositional diversity of a sequence

Let $s$ be a sequence of length $L$ over an alphabet of size $a\ge2$ (two in binary models, four for nucleic acids) and $1\le k<L$. Let $p_w$ be the frequency of the $k$-mer $w$ among the $L-k+1$ overlapping windows of $s$, and define the $k$-mer entropy

$$H_k(s)=-\sum_{w}p_w\log_2p_w .$$

Let $H_k^{\max}(L)$ be the largest value of $H_k$ over sequences of length $L$, and define the relative compositional diversity

$$C_k(s)=\frac{H_k(s)}{H_k^{\max}(L)}\in[0,1].$$

For a pool of molecules in which unique sequence $i$ makes up the fraction $n_i$ of molecules, the pool entropy is $D=-\sum_{i=1}^N n_i\log_2n_i$. Then:

1. $C_k(s)=0$ when all $k$-mer windows of $s$ are identical, and $C_k(s)=1$ when all $a^k$ possible $k$-mers appear equally often among the windows of $s$; $H_1$ is the Shannon entropy of the base composition, so that $C_1$ is its normalized form.
2. $D=0$ when all molecules are identical, and, among pools of sequences of length $L$, $D$ is maximal when all $a^L$ sequences are present in equal fractions.

## Remarks

**The source's version.** "$C_k(s)$ is zero when all subsequences are identical, and $C_k(s)$ is one when all possible subsequences appear equally often in $s$", where $C_k(s)$ "measures the heterogeneity of strings of length $k$ within sequence $s$", and "If $k = 1$, $H_k$ is just the Shannon entropy" ("Measuring compositional bias for a given sequence"); "$D$ is zero if all molecules are identical and $D$ is maximal when molecules are distributed uniformly through sequence space" ("Measuring diversity of a pool"). The source uses "sequence space" for all possible sequences of a given length: "high $C_k$ characterizes the vast majority of sequence space, because the number of different sequences corresponding to a particular composition is greater if the composition is more uniform" ("Measuring compositional bias for a given sequence"), and "Most of sequence space is of high compositional diversity. … The complete histogram for all possible sequences of shorter length is computable and is similar to that of the random sample of 50-mers" (Figure 1a). Of the maximum it says only that "The maximum possible $H_k$" "grows with total sequence length $L$".

The source leaves the size of the alphabet implicit, writing "$i = 1$ to $2^k$ for a binary string" and working with nucleic acids; the hypothesis $a \ge 2$ makes $C_k$ defined, as for $a = 1$ every $H_k$ is $0$.

## Depends on

- [Shannon entropy](../../../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/shannon-entropy.md)

## Proof depends on

- [A point mass has zero entropy](../../../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/shannon-entropy-pure.md)
- [Gibbs' inequality](../../../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/shannon-entropy-le-cross-entropy.md)

## Expansion

Items 1 and 2 are the zero and maximum cases of Shannon entropy.

Derived here, not stated in the source: the converses hold. $C_k(s)=0$ only when all $k$-mer windows of $s$ are identical: for $a\ge2$ and $1\le k<L$ a sequence whose first $k$ letters are equal and whose next letter differs has two distinct windows, so $H_k^{\max}(L)\ge H_k$ of that sequence $>0$, and $H_k(s)=0$ exactly when the window distribution is a point mass. Likewise $D=0$ only when all molecules are identical, as Shannon entropy vanishes only at a point mass; and for $N$ unique sequences $D\le\log_2N$, with equality exactly when the $N$ sequences are equally abundant, by Gibbs' inequality against the uniform distribution. If all $a^k$ possible $k$-mers appear equally often among the windows of $s$, then $p_w=a^{-k}$ for every $w$, so $H_k(s)=k\log_2a$, the largest entropy of any distribution on $a^k$ points; hence $H_k^{\max}(L)=k\log_2a$ and $C_k(s)=1$.

Derived here, not stated in the source: among pools of $N$ unique sequences, $D\le\log_2N$, with equality exactly when the $N$ sequences are equally abundant, as above. A pool of sequences of length $L$ has $N\le a^L$ unique sequences, so $D\le\log_2N\le L\log_2a$, with equality in both exactly when $N=a^L$ and the $N$ sequences are equally abundant, which is item 2's maximum.

Derived here, not stated in the source: $H_k^{\max}(L)\le\log_2\min\bigl(a^k,\,L-k+1\bigr)$, with equality when $L-k+1\le a^k$, attained by a sequence whose windows are all distinct (a prefix of the sequence obtained from a de Bruijn sequence of order $k$ by appending its first $k-1$ letters). Entropy is at most the logarithm of the support size, and the support of the window distribution has at most $a^k$ elements and at most $L-k+1$ windows. A de Bruijn sequence of order $k$ contains each $k$-mer exactly once as a cyclic window, so the sequence obtained by appending its first $k-1$ letters, of length $a^k+k-1$, has each $k$-mer exactly once as a window, and its prefixes have distinct windows. The source defines $H_k^{\max}$ only as the maximum possible value and compares $C_k$ only between sequences of equal length.

For $k>1$, $H_k$ distinguishes regular sequences that $H_1$ misses: an alternating binary sequence has maximal $H_1$ but $H_2$ near one bit rather than two.

In the source, $C_3$ (or $C_4$ for 50-mers) is the summary statistic: most of sequence space has high $C_k$, a tenfold monomer bias lowers average $C_4$ from about $0.94$ to $0.43$, known ribozymes of length 40 to 60 have average $C_4=0.970\pm0.013$, and in simulations of concatenation, template-directed ligation and hydrolysis the within-sequence $C_k$ and the pool entropy $D$ were highly correlated.

## Sources

- J. Derr, M. L. Manapat, S. Rajamani, K. Leu, R. Xulvi-Brunet, I. Joseph, M. A. Nowak and I. A. Chen, "Prebiotically plausible mechanisms increase compositional diversity of nucleic acid sequences", Nucleic Acids Research 40 (2012), 4711–4722, "Definitions and model" ("Measuring compositional bias for a given sequence", "Measuring diversity of a pool"), <https://doi.org/10.1093/nar/gks065> (PMC3378899).
