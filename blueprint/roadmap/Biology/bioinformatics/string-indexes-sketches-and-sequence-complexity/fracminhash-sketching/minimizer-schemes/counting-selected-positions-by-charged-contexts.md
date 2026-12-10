# Counting selected positions by charged contexts

This page relates the number of positions that a minimizer selects on a sequence to a count over its contexts, the pairs of consecutive windows. It answers how the selections of any minimizer can be counted locally, one context at a time.

**Minimizers.** Fix a string $S$ over an alphabet $\Sigma$ of size $\sigma$, a $k$-mer length $k$, a window size $w$, and a total order $O$ on $\Sigma^k$. A window is a substring of length $w + k - 1$ (exactly $w$ consecutive $k$-mers); the $(w, k, O)$ minimizer selects in each window the position of its smallest $k$-mer under $O$, ties broken by the leftmost occurrence. The selected positions of $S$ are the distinct positions selected in its windows. The sequence $S$ contains at least one window when its length $|S|$ is at least $w + k - 1$.

**Charged contexts.** A context is a substring of length $w + k$, i.e. $w + 1$ consecutive $k$-mers, i.e. two consecutive windows. It is charged if the minimizer selects different positions in its two windows. The charged contexts of $S$ are the charged contexts among all substrings of $S$ of length $w + k$.

**Lemma.** For any sequence and minimizer, the number of selected positions equals the number of charged contexts plus $1$, provided the sequence contains at least one window (that is, $|S| \ge w + k - 1$).

## Expansion

Scanning windows left to right, the selected position changes exactly at charged contexts, and the first window contributes one selection, giving the counting lemma.

## Sources

- H. Zheng, C. Kingsford, G. Marçais, "Sequence-specific minimizers via polar sets", Bioinformatics 37 (Supplement 1) (2021) i187–i195, Section 2.2.3, Lemma 2 (with Definition 4), <https://doi.org/10.1093/bioinformatics/btab313> (PMC8686682).
