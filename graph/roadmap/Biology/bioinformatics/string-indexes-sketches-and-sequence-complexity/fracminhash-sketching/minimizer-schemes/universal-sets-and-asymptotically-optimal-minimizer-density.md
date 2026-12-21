# Universal sets and asymptotically optimal minimizer density

Let $\Sigma$ be a finite alphabet of size $\sigma \ge 2$ and fix integers $k \ge 0$ and $w \ge 1$. A **window** is a string $\omega \in \Sigma^{w+k-1}$, viewed as $w$ consecutive $k$-mers. A **local scheme** is a map $f : \Sigma^{w+k-1} \to \{0, \dots, w-1\}$ choosing one $k$-mer per window. An **order** on $\Sigma^k$ is any function $\mathrm{ord} : \Sigma^k \to \mathbb{R}$, ties allowed, and the **minimizers scheme** of $\mathrm{ord}$ is the local scheme for which $f(\omega)$ is the left-most position of a $k$-mer of $\omega$ with the least value of $\mathrm{ord}$. At $k=0$, all $w$ candidate positions carry the empty word. For a word $S$ of length $m+w+k-1$, let $W_i$ be the window starting at $i$, for $0\le i\le m$. The particular density is the number of distinct positions $i+f(W_i)$ divided by $m+w$. The scheme has density $d_{f,k,w}$ if the expectation of this fraction on a uniformly random word of that length tends to $d_{f,k,w}$ as $m\to\infty$. Every density of a local scheme satisfies $1/w\le d_{f,k,w}\le 1$.

A set $U\subseteq\Sigma^k$ is **universal** if every window contains a $k$-mer in $U$. An order is **compatible** with $U$ if it gives each $k$-mer of $U$ a smaller value than every $k$-mer outside $U$. Write $\beta_w(D_{k,\sigma})$ for the minimum size of such a set.

**Lemma.** If $f_U$ is the minimizers scheme of an order compatible with a universal set $U$, then $f_U$ has a density, and

$$d_{f_U,k,w} \le \frac{|U|}{\sigma^k}.$$

**Corollary.** $\beta_w(D_{k,\sigma}) \ge \sigma^k / w$.

**Theorem (asymptotic optimality in $k$).** For fixed $w$, there are universal sets $U_k \subseteq \Sigma^k$ and injective orders $\mathrm{ord}_k$ on $\Sigma^k$ compatible with them such that, as $k \to \infty$, $|U_k|/\sigma^k \to 1/w$ and the minimizers schemes $f_k$ of the $\mathrm{ord}_k$ have densities $d_{f_k,k,w} \to 1/w$, the trivial lower bound.

## Remarks

The source's claims beyond the statement above. Marçais, DeBlasio and Kingsford prove the even-alphabet case by a hypercube construction (Theorem 1, Sections 2.2.1 and 3.1.4).

## Sources

- G. Marçais, D. DeBlasio, C. Kingsford, "Asymptotically optimal minimizers schemes", Bioinformatics 34(13) (2018) i13–i22, Section 2.1 (definitions), Lemma 1, Proposition 1 and Theorem 1 (with Propositions 3–4 for the binary construction), <https://doi.org/10.1093/bioinformatics/bty258>, PMCID PMC6037127.
