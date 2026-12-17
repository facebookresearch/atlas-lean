# Mismatch-profile formula for the gapped k-mer kernel

For DNA sequences, the number $M$ of all gapped $k$-mers of word length $l$ with $k$ informative positions is $M = \binom{l}{k} 4^k$. Let $K$ be the gkm-kernel of gapped $k$-mers of word length $l$ with $k$ informative positions, $1 \le k \le l$, and let $S_1$ and $S_2$ be sequences of length at least $l$, with full $l$-mers $u^{(1)}_1, \dots, u^{(1)}_{n_1}$ and $u^{(2)}_1, \dots, u^{(2)}_{n_2}$, where $n_1 = \mathrm{length}(S_1) - l + 1$ and $n_2 = \mathrm{length}(S_2) - l + 1$. Then the similarity score $K(S_1, S_2)$ is always between $0$ and $1$, and $K(S, S)$ is equal to $1$.

**Proposition (mismatch-profile formula).** Only the full $l$-mers present in the two sequences can contribute to the similarity score, via all gapped $k$-mers derived from them: the inner product is the double sum

$$\langle f(S_1), f(S_2) \rangle = \sum_{i=1}^{n_1} \sum_{j=1}^{n_2} h\big(u^{(1)}_i, u^{(2)}_j\big),$$

where $h(u, v)$ is the number of gapped $k$-mers common to two $l$-mers $u$ and $v$. It depends only on the number $m$ of mismatches between $u$ and $v$, $h(u, v) = h_m$, and grouping the $l$-mer pairs with the same number of mismatches gives

$$\langle f(S_1), f(S_2) \rangle = \sum_{m=0}^{l} N_m(S_1, S_2)\, h_m, \qquad h_m = \begin{cases} \binom{l - m}{k} & \text{if } l - m \ge k, \\ 0 & \text{otherwise,} \end{cases}$$

where the **mismatch profile** $N_m(S_1, S_2)$ is the number of pairs $(i, j)$ such that $u^{(1)}_i$ and $u^{(2)}_j$ have exactly $m$ mismatches. The direct and sequential evaluation of the kernel function between all training sequences requires $O(N^2 L^2)$ operations of mismatch counting between $l$-mer pairs, where $N$ is the number of training sequences and $L$ is the average sequence length.

## Depends on

- [Gapped k-mer kernel](gapped-k-mer-kernel-and-mismatch-profile.md)

## Remarks

Ghandi, Lee, Mohammad-Noori and Beer state these results in Results, "Calculation of sequence similarity score using gapped k-mers": the count $M = \binom{l}{k} 4^k$ for DNA sequences, before Eq. (1); that $K(S_1, S_2)$ always lies between 0 and 1 and that $K(S, S) = 1$, in the sentence after Eq. (1); that the similarity score gets contributions only from full l-mers found in both sequences, through the gapped k-mers they give rise to, and the double sum, Eq. (2), in the paragraph before it; the dependence of $h$ on the number of mismatches and the grouping, Eq. (3), and $h_m$, Eq. (4), in the sentences after Eq. (2); and the cost of evaluating the kernel function directly, one pair after another, on all pairs of training sequences, in the second paragraph after Eq. (4).

## Expansion

Expanding the inner product as a sum over feature coordinates and exchanging sums gives $\sum_{(P,w)} f_{(P,w)}(S_1) f_{(P,w)}(S_2) = \sum_{i,j} \#\{(P, w) : u^{(1)}_i|_P = w = u^{(2)}_j|_P\}$. For fixed $i, j$ and fixed $P$ there is at most one admissible $w$, and it exists exactly when the two $l$-mers agree on $P$, that is, when $P$ avoids the $m$ mismatch positions; there are $\binom{l-m}{k}$ such $P$. Grouping pairs by $m$ yields the profile formula. Computing $N_m$ for all training pairs is done either by direct pairwise mismatch counting or simultaneously with a $k$-mer tree; truncating the sum at a maximum mismatch number gives a faster approximation. Unlike the wildcard kernel, the number of gaps is fixed at $l - k$ rather than summed over.

Derived here, not stated in the source: there are $\binom{l}{k} b^k$ gapped $k$-mers, $\binom{l}{k}$ choices of $P$ and $b^k$ of $w$. For a sequence with fewer than $l$ letters the same count of windows gives $f(S) = 0$, and the quotient defining $K(S, S)$ reads $0/0$; for $|S| \ge l$ each full $l$-mer matches $\binom{l}{k} \ge 1$ gapped $k$-mers, so $f(S) \ne 0$. The kernel is positive semidefinite, being the inner product of the normalized feature vectors $f(S)/\lVert f(S) \rVert$. The coefficients $h_m$ are nonincreasing in $m$, strictly decreasing for $0 \le m \le l - k + 1$, and positive exactly when $m \le l - k$, so near-identical $l$-mers weigh most while $l$-mers with a few mismatches still contribute. For $k = l$, $h_0 = 1$ and $h_m = 0$ for $m \ge 1$, so the kernel is the normalized spectrum kernel of the contiguous $l$-mers.

## Sources

- M. Ghandi, D. Lee, M. Mohammad-Noori and M. A. Beer, "Enhanced regulatory sequence prediction using gapped k-mer features", PLoS Computational Biology 10 (2014), e1003711, Results, "Calculation of sequence similarity score using gapped k-mers": the count of gapped $k$-mers for DNA before Eq. (1), the sentence after Eq. (1), the paragraph before Eq. (2), Eqs. (2)–(4) with the clause after Eq. (2) that counts the full $l$-mers, and the second paragraph after Eq. (4), on the cost of "the direct and sequential evaluation of the kernel function", <https://doi.org/10.1371/journal.pcbi.1003711> (PMC4102394).
