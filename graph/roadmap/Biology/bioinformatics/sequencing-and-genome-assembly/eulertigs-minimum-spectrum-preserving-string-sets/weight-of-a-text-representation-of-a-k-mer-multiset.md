# Weight of a text representation of a k-mer multiset and the minimum-word criterion

**Weight of a text representation of a $k$-mer multiset** (Chen, Kitaev, Lang, Pyatkin and Tang 2025, Theorem 2.2 with equations (2.5) and (2.6) in its proof). Fix an integer $k > 0$, an alphabet (any type) and a finite multiset $\mathbb M$ of words over it, and write $|\mathbb M|$ for its size, multiplicities included. The [$k$-mers](../de-bruijn-graph-genome-assembly/kmers.md) of a word $w$ of length $|w| \ge k$ are its $|w| - k + 1$ windows of length $k$. A [text representation](../de-bruijn-graph-genome-assembly/is-text-representation.md) of $\mathbb M$ is a finite set $\mathbb W$ of words, each of length at least $k$, whose $k$-mer multisets have multiset union exactly $\mathbb M$, frequencies included; a multiset that has one therefore consists of $k$-mers. The [weight](../de-bruijn-graph-genome-assembly/weight.md) of a finite set of words is the integer

$$\omega(\mathbb W) = \sum_{w\in\mathbb W}|w| + |\mathbb W| - 1,$$

so the empty set has weight $-1$, and when every member of $\mathbb M$ has length $k$, its plain list has weight $\omega(\mathbb M) = (k+1)|\mathbb M| - 1$. Then:

1. every text representation $\mathbb W$ of $\mathbb M$ has weight $\omega(\mathbb W) = |\mathbb M| + k\,|\mathbb W| - 1$;
2. a text representation of $\mathbb M$ has the least weight among the text representations of $\mathbb M$ if and only if it has the fewest words among them;
3. every text representation $\mathbb W$ of $\mathbb M$ with $\omega(\mathbb W) < \omega(\mathbb M)$ satisfies, in the real numbers,

    $$\frac{\omega(\mathbb M)}{\omega(\mathbb W)} \le k+1-\frac{k^2}{|\mathbb M|+k-1} < k+1.$$

## Remarks

The source fixes no range for $k$: it calls a word of length $k$ a $k$-word or $k$-mer, and
takes the $k$-mer multiset of a word $w_1 w_2 \ldots w_\ell$, $\ell \ge k$, to consist of all its length-$k$
substrings, the words $w_i w_{i+1} \ldots w_{i+k-1}$ with $1 \le i \le \ell-k+1$ (Section 2.4).
Its Theorem 2.2 says that a compressed text representation $\mathbb{W}$ of a $k$-mer set
$\mathbb{M}$ has compression ratio $\omega(\mathbb{M})/\omega(\mathbb{W})<k+1$, and that among compressed representations the optimal
one is the one with the fewest words (Section 2.5), with the identity
$\omega(\mathbb{W}) = |\mathbb{M}| + k|\mathbb{W}| - 1$ (2.5) and the bound
$k+1-\frac{k^{2}}{|\mathbb{M}|+k-1}$ (2.6) in its proof. The page assumes $k \ge 1$. The source works
with the $(k-1)$-prefixes and suffixes of its $k$-mers: for a $k$-mer of length $k$, its prefix and suffix
mean its $(k-1)$-prefix and $(k-1)$-suffix (Section 2.4).

## Sources

- Herman Z. Q. Chen, Sergey Kitaev, Xiaoyu Lang, Artem Pyatkin, Runbin Tang, "Efficient $k$-mer dataset compression using Eulerian covers of de Bruijn graphs and BWT", RAIRO - Theoretical Informatics and Applications 59 (2025), 20, Theorem 2.2, Sections 2.4–2.5 (pp. 4–5), Eqs. (2.5)–(2.6), <https://doi.org/10.1051/ita/2025020>, read in the copy of the published article deposited at <https://strathprints.strath.ac.uk/id/document/5128309>.
- H. Z. Q. Chen, S. Kitaev, X. Lang, A. Pyatkin and R. Tang, "Efficient k-mer Dataset Compression Using Eulerian Covers of de Bruijn Graphs and BWT", preprint arXiv:2510.22404v1 (2025), Section 1 "Preliminaries" (Theorem 1 in Section 1.3; Sections 1.4 and 1.5, with Theorem 2), Section 2 "Algorithm for Minimum Compressed Text Representation" (Lemma 1, local Eulerization and Eulerian cover generation algorithms, complexity analysis), <https://doi.org/10.48550/arXiv.2510.22404>.
