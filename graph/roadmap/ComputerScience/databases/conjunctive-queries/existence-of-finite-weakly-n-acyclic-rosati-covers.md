# Finite N-conformal and weakly N-acyclic Rosati covers

Let $\tau$ be a finite relational signature of width $w$, let $I = I(\mathfrak A)$ be the finite [guarded bisimulation invariant](guarded-bisimulation-invariants-and-weakly-n-acyclic-covers.md) of a $\tau$-structure $\mathfrak A$, and let $N \ge 2$.

1. For $w > 1$ and any $m \ge M = (N^2 + N) / 2$, the depth-$N$ truncation projection $\pi : R^m_M \xrightarrow{\sim} R^m_N$ between [Rosati covers](rosati-cover-of-a-guarded-bisimulation-invariant.md) is a weakly $N$-acyclic guarded bisimilar cover: for every finite $\tau$-structure $S$ of domain size $|S| \le N$ and every homomorphism $h : S \to R^m_M$, there is a guarded tree-decomposable (not necessarily induced) substructure $T$ of $R^m_N$ containing both the projected elements $\pi(h(s))$ for $s \in S$ and all projected facts $R(\pi(h(\bar s)))$ for facts $R(\bar s)$ of $S$ (so that $\pi \circ h$ factors as a homomorphism $S \to T$ followed by the inclusion $T \hookrightarrow R^m_N$). In particular, taking $m = N^2$ and writing $|I| = |V(I)| + |E(I)|$ for the graph size of $I$, $R_N = R^m_N$ and $R_{N^2} = R^m_{N^2}$ are finite $\tau$-structures with $I(R_N) = I(R_{N^2}) = I$, $R_N$ is $N$-conformal, $R_{N^2} \xrightarrow{\sim} R_N$ is weakly $N$-acyclic, $|R_N| \le (w^{N^2 + 3} |I| + 1)^{w^{N+1}} \le \max(2, |I|)^{w^{O(N)}}$, and for fixed $w$ and $N$ the structure $R_N$ is computable in polynomial time from $I$. The construction assumes $w > 1$; the source treats width $1$ as trivial (Section 3.1, p. 13).
2. Consequently, for every finite $\tau$-structure (or finite hypergraph) $\mathfrak A$ of width $w$ and every $N \ge 2$, there exists a finite $N$-conformal, weakly $N$-acyclic guarded bisimilar cover $\mathfrak A^{(N)}$ of $\mathfrak A$ of size at most $\max(2, |\mathfrak A|)^{w^{O(N^2)}}$, which is conformal whenever $N > w$ and computable from $\mathfrak A$ in polynomial time for fixed $w$ and $N$.

## Depends on

- [Guarded bisimulation invariants and weakly N-acyclic covers](guarded-bisimulation-invariants-and-weakly-n-acyclic-covers.md)
- [Rosati cover of a guarded bisimulation invariant](rosati-cover-of-a-guarded-bisimulation-invariant.md)

## Proof depends on

- [Invariance, truncation covers and N-conformality of the Rosati cover](n-conformality-of-the-rosati-cover.md)

## Sources

- V. Bárány, G. Gottlob and M. Otto, "Querying the Guarded Fragment", *Logical Methods in Computer Science* 10(2:3), 2014, pp. 1–35, doi:10.2168/LMCS-10(2:3)2014 (read in the published version at arXiv:1309.5822v4, <https://arxiv.org/abs/1309.5822v4>), Section 1.3, Theorem 1.4 (p. 5); Section 3, Theorem 3.1 (p. 13); Section 3.1 (p. 13); Section 3.2 (p. 17, which bounds the number of terms by $(J |I|^{O(w)})^{w^{N+1}} = |I|^{w^{O(N)}}$ for $m = N^2$; the explicit symbol count $J w |I|$ with $|I| = |V(I)| + |E(I)|$, the $+1$ term and $\max(2, \cdot)$ are derived here to cover size $1$); and Section 3.5, Proposition 3.8 and Lemma 3.9 (pp. 19–20).
