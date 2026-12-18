# Invariance, truncation covers and N-conformality of the Rosati cover

Let $I$ be a finite [guarded bisimulation invariant](guarded-bisimulation-invariants-and-weakly-n-acyclic-covers.md) over a finite relational signature $\tau$ of width $w > 1$, let $m \ge N \ge 2$, and let $R^m_N$ be the [$N$-th Rosati cover](rosati-cover-of-a-guarded-bisimulation-invariant.md) of $I$.

1. **Preservation of the invariant.** $R^m_N$ is a finite $\tau$-structure (and hypergraph) with $I(R^m_N) = I$; in particular, every tuple in $\bigcup_{r \ge 0} K^r_N(e)$ realizes the guarded bisimulation type $e \in I$, and $R^m_N \sim_g \mathfrak A$ for every $\tau$-structure $\mathfrak A$ with $I(\mathfrak A) = I$. Writing $|I| = |V(I)| + |E(I)|$ for the graph size of $I$ (counting vertices and edges) and $J = w^{m+2}$, the term signature has at most $J w |I|$ constant and function symbols and each term of height at most $N$ contains at most $w^{N+1}$ symbols, so $|R^m_N| \le (J w |I| + 1)^{w^{N+1}}$; in particular, for $m = N^2$, $|R^m_N| \le \max(2, |I|)^{w^{O(N)}}$.
2. **Chain of truncation covers.** For every $k$ with $2 \le k < N$, every $r \ge 0$ and every $e \in I$, $H^r_N(e) / k = H^r_k(e)$, and truncation at depth $k$ is a surjective homomorphism inducing a guarded bisimilar cover $R^m_N \xrightarrow{\sim} R^m_k$.
3. **$N$-conformality.** For every $l$ with $2 \le l \le N$ and all elements $t_0, \dots, t_{l-1}$ of $R^m_N$ whose pairwise subsets $\{t_i, t_j\}$ are all guarded, the entire $l$-clique $\{t_0, \dots, t_{l-1}\}$ is guarded in $R^m_N$; thus $R^m_N$ is $N$-conformal.

## Depends on

- [Guarded bisimulation invariants and weakly N-acyclic covers](guarded-bisimulation-invariants-and-weakly-n-acyclic-covers.md)
- [Rosati cover of a guarded bisimulation invariant](rosati-cover-of-a-guarded-bisimulation-invariant.md)

## Sources

- V. Bárány, G. Gottlob and M. Otto, "Querying the Guarded Fragment", *Logical Methods in Computer Science* 10(2:3), 2014, pp. 1–35, doi:10.2168/LMCS-10(2:3)2014 (read in the published version at arXiv:1309.5822v4, <https://arxiv.org/abs/1309.5822v4>), Section 3.1, Lemma 3.2 (p. 15), Lemma 3.4 (pp. 15–16) and Lemma 3.5 (p. 16); Section 3.2 (p. 17, which bounds the number of terms by $(J |I|^{O(w)})^{w^{N+1}} = |I|^{w^{O(N)}}$ for $m = N^2$; the explicit symbol count $J w |I|$ with $|I| = |V(I)| + |E(I)|$, the $+1$ term and $\max(2, |I|)$ are derived here to cover $|I| = 1$); Section 3.3, Lemma 3.6 (pp. 17–18); and Section 3.4, Proposition 3.7 (pp. 18–19).
