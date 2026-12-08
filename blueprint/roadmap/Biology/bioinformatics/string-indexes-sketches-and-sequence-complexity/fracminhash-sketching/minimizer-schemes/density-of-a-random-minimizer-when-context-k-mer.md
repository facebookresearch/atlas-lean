# Density of a random minimizer when context k-mers are distinct

This page concerns a random minimizer applied to one fixed sequence in which no context repeats a $k$-mer. It answers what specific density the random minimizer then has on that sequence.

**Minimizers.** Fix a string $S$ of length $|S|$ over an alphabet $\Sigma$ of size $\sigma$, a $k$-mer length $k$, a window size $w$, and a total order $O$ on $\Sigma^k$. A window is a substring of length $w + k - 1$ (exactly $w$ consecutive $k$-mers); the $(w, k, O)$ minimizer selects in each window the position of its smallest $k$-mer under $O$, ties broken by the leftmost occurrence. The specific density on $S$ is the number of distinct selected positions divided by $|S|$. A random minimizer uses an order drawn uniformly at random among all total orders of $\Sigma^k$.

**Contexts.** A context is a substring of length $w + k$, i.e. $w + 1$ consecutive $k$-mers, i.e. two consecutive windows. A string $S$ with $|S| \ge w + k$ has $N = |S| - w - k + 1$ contexts.

**Proposition.** Let $|S| \ge w + k$, and suppose that all $w + 1$ $k$-mers of every context of $S$ are distinct. Then a random minimizer selects in expectation $1 + 2N/(w+1)$ positions of $S$, and the density is $2/(w+1)$ in expectation, up to a vanishing additive term: the expected specific density is $\bigl(1 + 2N/(w+1)\bigr)/|S|$, which differs from $2/(w+1)$ by at most $(w+k)/|S|$.

## Expansion

When all $k$-mers of a context are distinct, its energy, the probability that a random minimizer selects different positions in its two windows, equals the baseline $2/(w+1)$. The expected number of selected positions is $1$ plus the sum of the energies of all contexts, which here is $1 + 2N/(w+1)$. Dividing by $|S|$ gives the expected specific density.

## Sources

- H. Zheng, C. Kingsford, G. Marçais, "Sequence-specific minimizers via polar sets", Bioinformatics 37 (Supplement 1) (2021) i187–i195, Section 2.2.3, remark after Lemma 4 (with Lemma 3), <https://doi.org/10.1093/bioinformatics/btab313> (PMC8686682).
