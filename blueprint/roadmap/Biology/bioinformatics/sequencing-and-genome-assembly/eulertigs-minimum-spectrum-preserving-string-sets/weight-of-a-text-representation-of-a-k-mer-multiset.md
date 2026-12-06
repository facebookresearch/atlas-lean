# Weight of a text representation of a k-mer multiset and the minimum-word criterion

**Definitions.** Fix a positive integer $k$. For a word $w=w_1\cdots w_\ell$ with $\ell\ge k$, its $k$-mer multiset $\mathrm{km}(w)$ consists of the $\ell-k+1$ windows $w_i\cdots w_{i+k-1}$; for a set of words $\mathbb W$, $\mathrm{km}(\mathbb W)$ is the multiset union. A *text representation* of a $k$-mer multiset $\mathbb M$ is a set of words $\mathbb W$ with $\mathrm{km}(\mathbb W)=\mathbb M$ (frequencies included). Its *weight*, the total length with one separator between consecutive words, is

$$\omega(\mathbb W) = \sum_{w\in\mathbb W}|w| + |\mathbb W| - 1,$$

and storing $\mathbb M$ as a plain list of $k$-mers has weight $\omega(\mathbb M) = (k+1)|\mathbb M| - 1$. $\mathbb W$ is a *compressed* text representation if $\omega(\mathbb W)<\omega(\mathbb M)$, with compression ratio $\mathrm{cr}_{\mathbb M}(\mathbb W)=\omega(\mathbb M)/\omega(\mathbb W)$.

**Theorem.** For every text representation $\mathbb W$ of $\mathbb M$,

$$\omega(\mathbb W) = |\mathbb M| + k\,|\mathbb W| - 1.$$

Hence the weight-optimal representations are exactly those with the fewest words,

$$\arg\min_{\mathrm{km}(\mathbb W)=\mathbb M}\omega(\mathbb W) = \arg\min_{\mathrm{km}(\mathbb W)=\mathbb M}|\mathbb W|,$$

and every compressed representation satisfies

$$\mathrm{cr}_{\mathbb M}(\mathbb W) \le k+1-\frac{k^2}{|\mathbb M|+k-1} < k+1.$$

## Remarks

The source fixes no range for $k$: "A word of length $k$ is known as a $k$-word or $k$-mer", and
the $k$-mer multiset of a word $w_1 w_2 \ldots w_\ell$, $\ell \ge k$, "consists of all its patterns
of length $k$, i.e., $w_i w_{i+1} \ldots w_{i+k-1}$ where $1 \le i \le \ell-k+1$" (Section 2.4).
Its Theorem 2.2 reads: "If $\mathbb{W}$ is a compressed text representation of a $k$-mer set
$\mathbb{M}$, then $\mathrm{cr}_{\mathbb{M}}(\mathbb{W})<k+1$ and the optimal compressed
representation consists of the minimum number of words" (Section 2.5), with the identity
$\omega(\mathbb{W}) = |\mathbb{M}| + k|\mathbb{W}| - 1$ (2.5) and the bound
$k+1-\frac{k^{2}}{|\mathbb{M}|+k-1}$ (2.6) in its proof. The statement above takes $k$ positive for two
reasons: at $k = 0$ the minimum-word criterion fails (see the Expansion), and the source works with
the $(k-1)$-prefixes and suffixes of its $k$-mers: "the prefix and suffix of a $k$-mer of length $k$
refer to its $(k-1)$-prefix and $(k-1)$-suffix, respectively" (Section 2.4).

## Depends on

- [The k-mers of a string](../de-bruijn-graph-genome-assembly/kmers.md)

## Expansion

Each word $w$ contributes $|w|-k+1$ $k$-mers, so $|\mathbb M| = \sum_w|w| - (k-1)|\mathbb W|$; substituting into the weight gives the identity. The weight is therefore an increasing affine function of the number of words, and the best possible case is a single word, $\omega=|\mathbb M|+k-1$, which yields the ratio bound. In de Bruijn graph terms, each word spells a trail and the words of $\mathbb W$ form an edge-disjoint trail cover of the de Bruijn multigraph of $\mathbb M$, so minimizing weight is the same as finding an Eulerian cover with the fewest trails (see minimum Eulerian covers).

Derived here, not stated in the source: the statement holds for every positive $k$, $k = 1$
included, where a $k$-mer is a single letter, $|\mathbb M| = \sum_w |w|$ and
$\omega(\mathbb W) = |\mathbb M| + |\mathbb W| - 1$. It needs $k \ge 1$: for $k = 0$ the identity
still reads $\omega(\mathbb W) = |\mathbb M| - 1$, the same for every representation, so the
minimum-word criterion fails. For instance, the multiset of three copies of the empty word is
represented by the one word $ab$ and by the two words $\varepsilon$ and $a$, both of weight $2$.

## Sources

- Herman Z. Q. Chen, Sergey Kitaev, Xiaoyu Lang, Artem Pyatkin, Runbin Tang, "Efficient $k$-mer dataset compression using Eulerian covers of de Bruijn graphs and BWT", RAIRO - Theoretical Informatics and Applications 59 (2025), 20, Theorem 2.2, Sections 2.4–2.5 (pp. 4–5), Eqs. (2.5)–(2.6), <https://doi.org/10.1051/ita/2025020>, read in the copy of the published article deposited at <https://strathprints.strath.ac.uk/id/document/5128309>.
- H. Z. Q. Chen, S. Kitaev, X. Lang, A. Pyatkin and R. Tang, "Efficient k-mer Dataset Compression Using Eulerian Covers of de Bruijn Graphs and BWT", preprint arXiv:2510.22404v1 (2025), Section 1 "Preliminaries" (Theorem 1 in Section 1.3; Sections 1.4 and 1.5, with Theorem 2), Section 2 "Algorithm for Minimum Compressed Text Representation" (Lemma 1, local Eulerization and Eulerian cover generation algorithms, complexity analysis), <https://doi.org/10.48550/arXiv.2510.22404>.
