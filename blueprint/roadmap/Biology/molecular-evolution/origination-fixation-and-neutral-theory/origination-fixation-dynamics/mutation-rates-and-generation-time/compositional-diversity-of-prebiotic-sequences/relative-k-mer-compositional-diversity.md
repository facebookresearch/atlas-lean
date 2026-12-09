# k-mer compositional diversity and pool entropy

For a sequence $s$ of length $L$ and a length $k<L$, let $i$ be the index of a unique string of length $k$ ($i=1$ to $2^k$ for a binary string) and $p_i$ the frequency of the $i$th $k$-mer within $s$, and let

$$H_k(s)=-\sum_i p_i\log_2 p_i .$$

If $k=1$, $H_k$ is the Shannon entropy. The maximum possible $H_k$, written $H_k^{\max}(L)$, grows with the total sequence length $L$, and the relative compositional diversity of $s$ is

$$C_k(s)=\frac{H_k(s)}{H_k^{\max}(L)} .$$

$C_k(s)$ is zero when all subsequences are identical, and $C_k(s)$ is one when all possible subsequences appear equally often in $s$.

For a pool of molecules, let $i$ be an index for unique sequences, $N$ the total number of unique sequences in the pool and $n_i$ the fraction of sequences in the pool that consist of copies of the $i$th sequence. The population-level entropy of the pool is

$$D=-\sum_{i=1}^{N}n_i\log_2 n_i .$$

$D$ is zero if all molecules are identical and $D$ is maximal when molecules are distributed uniformly through sequence space.

## Remarks

**The source's claims beyond the statement above.**

> $C_k(s)$ measures the heterogeneity of strings of length $k$ within sequence $s$.
>
> First, high $C_k$ characterizes the vast majority of sequence space, because the number of different sequences corresponding to a particular composition is greater if the composition is more uniform (43).
>
> Most of sequence space is of high compositional diversity. […] The complete histogram for all possible sequences of shorter length is computable and is similar to that of the random sample of 50-mers

— J. Derr et al., *Nucleic Acids Research* 40 (2012), "Definitions and model", "Measuring compositional bias for a given sequence", and Figure 1a.

## Depends on

- [Shannon entropy](../../../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/shannon-entropy.md)

## Proof depends on

- [A point mass has zero entropy](../../../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/shannon-entropy-pure.md)
- [Gibbs' inequality](../../../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/shannon-entropy-le-cross-entropy.md)

## Expansion

For $k>1$, the $H_k$ reveal information that $H_1$ by itself does not: when most sequences are alternating, such as 01010101…, $H_1$ is high while $H_2$ is low.

In the source, $C_3$ (or $C_4$ for 50-mers) is the summary statistic: most of sequence space has high $C_k$, a tenfold bias in composition lowers the average $C_k$ from $0.94$ to $0.43$, known ribozyme sequence families of length 40 to 60 have average $C_4=0.970\pm0.013$, and in simulations of concatenation, template-directed ligation and hydrolysis the within-sequence $C_k$ and the pool entropy $D$ were highly correlated.

## Related topics

- [Relative Diversity](relative-diversity.md)
- [Kmer Entropy](kmer-entropy.md)
- [Max Kmer Entropy](max-kmer-entropy.md)
- [Pool Entropy](pool-entropy.md)

## Sources

- J. Derr, M. L. Manapat, S. Rajamani, K. Leu, R. Xulvi-Brunet, I. Joseph, M. A. Nowak and I. A. Chen, "Prebiotically plausible mechanisms increase compositional diversity of nucleic acid sequences", Nucleic Acids Research 40 (2012), 4711–4722, "Definitions and model" ("Measuring compositional bias for a given sequence", "Measuring diversity of a pool"), Figure 1 and Results ("Simulation: diversity of the pool"), <https://doi.org/10.1093/nar/gks065> (PMC3378899); the displayed definitions of $H_k$ and $D$ in the typeset article, pp. 4713 and 4715, <https://escholarship.org/content/qt7t03r70d/qt7t03r70d.pdf>.
