# Expected selections of a random minimizer

This page concerns a random minimizer applied to one fixed sequence. It answers how the expected number of positions that the minimizer selects on that sequence relates to the energies of the contexts of the sequence.

**Minimizers.** Fix a string $S$ over an alphabet $\Sigma$ of size $\sigma$, a $k$-mer length $k$, a window size $w$, and a total order $O$ on $\Sigma^k$. A window is a substring of length $w + k - 1$ (exactly $w$ consecutive $k$-mers); the $(w, k, O)$ minimizer selects in each window the position of its smallest $k$-mer under $O$, ties broken by the leftmost occurrence. The selected positions of $S$ are the distinct positions selected in its windows. A random minimizer uses an order drawn uniformly at random among all total orders of $\Sigma^k$. The sequence $S$ contains at least one window when its length $|S|$ is at least $w + k - 1$.

**Charged contexts.** A context is a substring of length $w + k$, i.e. $w + 1$ consecutive $k$-mers, i.e. two consecutive windows. It is charged if the minimizer selects different positions in its two windows.

**Energy.** The energy $E(c)$ of a context $c$ is the probability that $c$ is charged under a random minimizer.

**Lemma.** For a string $S$ that contains at least one window, the expected number of positions a random minimizer selects in $S$ is $1 + E_0(S)$ with initial energy $E_0(S) = \sum_c E(c)$, the sum running over every context $c$ of $S$.

## Expansion

The number of selected positions equals the number of charged contexts plus $1$. Summing over contexts and using linearity of expectation gives $1 + E_0(S)$.

## Sources

- H. Zheng, C. Kingsford, G. Marçais, "Sequence-specific minimizers via polar sets", Bioinformatics 37 (Supplement 1) (2021) i187–i195, Section 2.2.3, Lemma 3, <https://doi.org/10.1093/bioinformatics/btab313> (PMC8686682).
