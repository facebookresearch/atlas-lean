# Björklund–Husfeldt–Koivisto set partitioning via inclusion–exclusion

Björklund, Husfeldt and Koivisto count the ways to cover or partition an $n$-element set by $k$ members of a set family in $2^n n^{O(1)}$ time, by inclusion–exclusion over subsets combined with the fast zeta transform; in particular the chromatic number of an $n$-vertex graph is computable in $2^n n^{O(1)}$ time.

**Theorem (Björklund, Husfeldt and Koivisto, 2009).** Let $N$ be a finite set with $n = |N| \ge 1$ elements and let $\mathcal{F}$ be a family of nonempty subsets of $N$, given by an algorithm that decides membership $S \in \mathcal{F}$ in time polynomial in $n$. For an integer $k$ with $1 \le k \le n$, let $c_k(\mathcal{F})$ be the number of ordered $k$-tuples $(S_1, \dots, S_k) \in \mathcal{F}^k$ with $S_1 \cup \dots \cup S_k = N$ (*$k$-covers*), and let $p_k(\mathcal{F})$ be the number of those $k$-covers whose members are pairwise disjoint (*ordered $k$-partitions*). For $X \subseteq N$ let $a(X)$ be the number of members of $\mathcal{F}$ contained in $X$. Then

$$
c_k(\mathcal{F}) = \sum_{X \subseteq N} (-1)^{|N \setminus X|}\, a(X)^k ,
$$

and there is a deterministic algorithm that computes $c_k(\mathcal{F})$ and $p_k(\mathcal{F})$ (hence decides whether $N$ can be covered, respectively partitioned, by $k$ members of $\mathcal{F}$) in $2^n n^{O(1)}$ time and space, counting bit operations; the integers involved have $n^{O(1)}$ bits. Applied to the family of nonempty independent sets of a graph $G$ on $n$ vertices, this computes the chromatic number $\chi(G)$, the least $k$ with $p_k > 0$, in $2^n n^{O(1)}$ time.

## Expansion

The covering formula is inclusion–exclusion: a $k$-tuple of members contained in $X$ is counted by $a(X)^k$, and alternating over $X$ leaves exactly the tuples whose union is $N$. All $2^n$ values $a(X)$ are the zeta transform $a(X) = \sum_{S \subseteq X} [S \in \mathcal{F}]$ of the indicator of $\mathcal{F}$, which Yates's algorithm computes with $O(2^n n)$ additions, one coordinate at a time. For partitions the same scheme is run on polynomials: replace $a(X)$ by $a(X; z) = \sum_{S \subseteq X,\, S \in \mathcal{F}} z^{|S|}$, so that $p_k$ is the coefficient of $z^n$ in $\sum_{X} (-1)^{|N \setminus X|} a(X; z)^k$, since a $k$-tuple with union $N$ and total size $n$ is exactly a partition. The true degree of $a(X; z)^k$ can be as large as $kn$ (for instance when $N \in \mathcal{F}$), so all products are computed in the truncated ring $\mathbb{Z}[z]/(z^{n+1})$, discarding powers above $z^n$; this does not affect the coefficient of $z^n$. Truncated polynomials have $n + 1$ coefficients of $n^{O(1)}$ bits, so every step costs $n^{O(1)}$ bit operations.

For the chromatic number one applies the partition count to independent sets (membership is checkable in polynomial time) for $k = 1, 2, \dots$; colour classes may be taken nonempty and pairwise disjoint, so $\chi(G)$ is the least $k$ with $p_k > 0$.

Key unstated prerequisites needed before this node is ready for formalization:

- Inclusion–exclusion over the subset lattice: $\sum_{X \supseteq Y} (-1)^{|N \setminus X|} = [Y = N]$ for $Y \subseteq N$, which yields the covering formula.
- The fast zeta transform (Yates's algorithm): all subset sums $\sum_{S \subseteq X} f(S)$, $X \subseteq N$, with $O(2^n n)$ ring operations.
- The size-graded refinement: a $k$-cover whose sizes add up to $n$ is a partition, so partitions are read off the coefficient of $z^n$.
- Bit-size bounds: $a(X) \le 2^n$, so all intermediate integers have $O(nk) = O(n^2)$ bits.

## Depends on

None.

## Proof depends on

None.

## Sources

- A. Björklund, T. Husfeldt and M. Koivisto, "Set Partitioning via Inclusion-Exclusion", SIAM Journal on Computing 39(2) (2009), 546–563, [https://doi.org/10.1137/070683933](https://doi.org/10.1137/070683933) (main theorems on counting covers and partitions and on the chromatic number in $2^n n^{O(1)}$ time, stated in Section 1, with the inclusion–exclusion formulas and the fast zeta transform in the subsequent sections).
