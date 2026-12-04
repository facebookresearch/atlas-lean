# Gapped k-mer kernel and its mismatch-profile formula

Fix a finite alphabet $\mathcal{A}$ of size $b$ (for DNA $b = 4$), a word length $l$ and a number of informative positions $k$ with $1 \le k \le l$. A **gapped $k$-mer** is a pair $(P, w)$ where $P \subseteq \{1, \dots, l\}$ with $|P| = k$ is a set of informative positions and $w \in \mathcal{A}^P$ assigns a letter to each of them; the remaining $l - k$ positions are gaps (wildcards); for DNA there are $\binom{l}{k} 4^k$ gapped $k$-mers. For a sequence $S$ of length $|S| \ge l$, with $n = |S| - l + 1$ full $l$-mers $u_1, \dots, u_n$ (its length-$l$ windows), let $f_{(P,w)}(S)$ be the number of windows $u_i$ whose restriction to $P$ equals $w$, and let $f(S)$, indexed by the gapped $k$-mers, be the feature vector. The **gkm-kernel** of two such sequences is the normalized inner product

$$K(S_1, S_2) = \frac{\langle f(S_1), f(S_2) \rangle}{\sqrt{\langle f(S_1), f(S_1) \rangle \, \langle f(S_2), f(S_2) \rangle}}, \qquad \langle f(S_1), f(S_2) \rangle = \sum_{(P, w)} f_{(P,w)}(S_1)\, f_{(P,w)}(S_2),$$

the sum being over all gapped $k$-mers. $K(S_1, S_2)$ is always between $0$ and $1$, and $K(S, S) = 1$.

**Proposition (mismatch-profile formula).** Let $u^{(1)}_1, \dots, u^{(1)}_{n_1}$ and $u^{(2)}_1, \dots, u^{(2)}_{n_2}$ be the full $l$-mers of $S_1$ and $S_2$, and let $h(u, v)$ be the number of gapped $k$-mers that two $l$-mers $u$ and $v$ both match. Then

$$\langle f(S_1), f(S_2) \rangle = \sum_{i=1}^{n_1} \sum_{j=1}^{n_2} h\big(u^{(1)}_i, u^{(2)}_j\big),$$

$h(u, v) = h_m$ depends only on the number $m$ of mismatches between $u$ and $v$, and

$$\langle f(S_1), f(S_2) \rangle = \sum_{m=0}^{l} N_m(S_1, S_2)\, h_m, \qquad h_m = \begin{cases} \binom{l - m}{k} & \text{if } l - m \ge k, \\ 0 & \text{otherwise,} \end{cases}$$

where the **mismatch profile** $N_m(S_1, S_2)$ is the number of pairs of full $l$-mers of $S_1$ and $S_2$ with exactly $m$ mismatches. Evaluating the kernel this way needs only the pairs of full $l$-mers, not the gapped $k$-mers: evaluating it directly between all pairs of $N$ training sequences of average length $L$ takes $O(N^2 L^2)$ mismatch counts between $l$-mer pairs.

## Remarks

Ghandi, Lee, Mohammad-Noori and Beer state that $K(S, S)$ is equal to $1$ (Results, "Calculation of sequence similarity score using gapped k-mers", the sentence after Eq. (1)), which presupposes a full $l$-mer, that is, a sequence of at least $l$ letters; their count $n = \mathrm{length}(S) - l + 1$ of full $l$-mers (the clause after Eq. (2) that defines $n_1$ and $n_2$) is $0$ at length $l - 1$. They use the kernel in a support vector machine, gkm-SVM.

## Expansion

Expanding the inner product as a sum over feature coordinates and exchanging sums gives $\sum_{(P,w)} f_{(P,w)}(S_1) f_{(P,w)}(S_2) = \sum_{i,j} \#\{(P, w) : u^{(1)}_i|_P = w = u^{(2)}_j|_P\}$. For fixed $i, j$ and fixed $P$ there is at most one admissible $w$, and it exists exactly when the two $l$-mers agree on $P$, that is, when $P$ avoids the $m$ mismatch positions; there are $\binom{l-m}{k}$ such $P$. Grouping pairs by $m$ yields the profile formula. Computing $N_m$ for all training pairs is done either by direct pairwise mismatch counting or simultaneously with a $k$-mer tree; truncating the sum at a maximum mismatch number gives a faster approximation. Unlike the wildcard kernel, the number of gaps is fixed at $l - k$ rather than summed over.

Derived here, not stated in the source: there are $\binom{l}{k} b^k$ gapped $k$-mers, $\binom{l}{k}$ choices of $P$ and $b^k$ of $w$. A sequence with fewer than $l$ letters has no full $l$-mer, so $f(S) = 0$ and the quotient defining $K(S, S)$ reads $0/0$; for $|S| \ge l$ each full $l$-mer matches $\binom{l}{k} \ge 1$ gapped $k$-mers, so $f(S) \ne 0$. The kernel is positive semidefinite, being the inner product of the normalized feature vectors $f(S)/\lVert f(S) \rVert$. The coefficients $h_m$ are nonincreasing in $m$, strictly decreasing for $0 \le m \le l - k + 1$, and positive exactly when $m \le l - k$, so near-identical $l$-mers weigh most while $l$-mers with a few mismatches still contribute. For $k = l$, $h_0 = 1$ and $h_m = 0$ for $m \ge 1$, so the kernel is the normalized spectrum kernel of the contiguous $l$-mers.

## Sources

- M. Ghandi, D. Lee, M. Mohammad-Noori and M. A. Beer, "Enhanced regulatory sequence prediction using gapped k-mer features", PLoS Computational Biology 10 (2014), e1003711, Results, "Calculation of sequence similarity score using gapped k-mers": the gapped $k$-mers and the feature vector before Eq. (1), Eq. (1) and the sentence after it, and Eqs. (2)–(4), with the clause after Eq. (2) that counts the full $l$-mers, and the cost of the direct evaluation (the second paragraph after Eq. (4)), <https://doi.org/10.1371/journal.pcbi.1003711> (PMC4102394).
