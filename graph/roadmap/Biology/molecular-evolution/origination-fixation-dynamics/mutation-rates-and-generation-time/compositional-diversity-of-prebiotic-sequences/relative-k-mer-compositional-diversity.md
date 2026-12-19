# Relative k-mer compositional diversity

The k-mer entropy of a sequence measures how evenly its length-$k$ substrings are spread; dividing by the largest value that any sequence of the same length can reach gives the relative compositional diversity.

**Definition.** Let $a \ge 2$ be the size of the alphabet $\{0, \dots, a-1\}$, let $L$ be a length and $k \le L$. For a sequence $s : \{0, \dots, L-1\} \to \{0, \dots, a-1\}$ the [$k$-mer windows](kmer-window.md) of $s$ are the $L - k + 1$ overlapping substrings $(s_i, s_{i+1}, \dots, s_{i+k-1})$ for $i = 0, \dots, L-k$, and the [empirical $k$-mer distribution](kmer-pmf.md) gives each string $w$ of length $k$ the probability $p_w$ equal to the fraction of the windows equal to $w$. The [$k$-mer entropy](kmer-entropy.md) of $s$ is the Shannon entropy in bits,

$$H_k(s)=-\sum_w p_w\log_2 p_w ,$$

and the [maximum $k$-mer entropy](max-kmer-entropy.md) $H_k^{\max}(L)$ is the largest value of $H_k$ over all $a^L$ sequences of length $L$. The **relative compositional diversity** of $s$ is

$$C_k(s)=\frac{H_k(s)}{H_k^{\max}(L)} .$$

For $k = L$ or $k = 0$ the maximum $H_k^{\max}(L)$ is $0$, and the quotient is then taken as $0$.

## Remarks

**The source's claims beyond the statement above.**

J. Derr et al., *Nucleic Acids Research* 40 (2012), "Definitions and model", "Measuring compositional bias for a given sequence", and Figure 1a: $C_k(s)$ measures how heterogeneous the length-$k$ strings within the sequence $s$ are. High $C_k$ is typical of almost all of sequence space, since a composition admits more distinct sequences the more uniform it is (43). Compositional diversity is high across the greater part of sequence space, and for shorter lengths the full histogram over every possible sequence can be computed and resembles the histogram of the 50-mers sampled at random.

The definition of the pool entropy $D$ of a pool of molecules is on [Pool Entropy](pool-entropy.md), and the properties of $C_k$ and $D$ (the maximum is positive for $1 \le k < L$, $0 \le C_k \le 1$ with $C_k = 0$ exactly when all windows are equal, $H_1$ is the Shannon entropy of the base composition, bounds and equality cases for $H_k^{\max}$, and the bounds on $D$) are stated on [Kmer compositional diversity](kmer-compositional-diversity.md).

## Sources

- J. Derr, M. L. Manapat, S. Rajamani, K. Leu, R. Xulvi-Brunet, I. Joseph, M. A. Nowak and I. A. Chen, "Prebiotically plausible mechanisms increase compositional diversity of nucleic acid sequences", Nucleic Acids Research 40 (2012), 4711–4722, "Definitions and model" ("Measuring compositional bias for a given sequence"), <https://doi.org/10.1093/nar/gks065> (PMC3378899); the displayed definitions of $H_k$ in the typeset article, p. 4713, <https://escholarship.org/content/qt7t03r70d/qt7t03r70d.pdf>.
