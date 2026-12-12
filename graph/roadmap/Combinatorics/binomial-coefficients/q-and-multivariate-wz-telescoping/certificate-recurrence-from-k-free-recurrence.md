# Certificate recurrences from k-free recurrences

Dividing a $\mathbf{k}$-free recurrence operator successively by $K_1 - 1, \dots, K_r - 1$ turns it into a certificate recurrence: a principal part in $n$ alone plus delta parts in the summation variables. A division can leave a trivial remainder, and a multiplication by a falling factorial of the summation variable repairs that.

Let $R$ be a ring, let $N$ be the shift in $n$ and $K_1, \dots, K_r$ the shifts in $k_1, \dots, k_r$, and work in the Ore algebra $R[n, \mathbf{k}]\langle N, \mathbf{K}\rangle$ of linear recurrence operators, where $K_l k_l = (k_l + 1) K_l$. A **certificate recurrence operator in $n$ with delta parts in $\mathbf{k}$** is one of the form

$$
S_0(n, N) + \sum_{l=1}^{r} (K_l - 1)\, S_l, \qquad S_l \in R[n, \mathbf{k}]\langle N, \mathbf{K}\rangle,
$$

with $S_0$, its **principal part**, nontrivial and free of $\mathbf{k}$; it is nontrivial when $S_0$ is.

**Theorem (Wegschaider, Theorem 3.2).** Let $F(n, \mathbf{k})$ be annihilated by a recurrence operator $P \in R[n]\langle N, \mathbf{K}\rangle$ that is free of $\mathbf{k}$. Then $F$ is also annihilated by a nontrivial certificate recurrence operator in $n$ with delta parts in $\mathbf{k}$, and one can be constructed from $P$ by dividing successively by $K_1 - 1, \dots, K_r - 1$.

The construction is an induction on $l$ producing operators

$$
P_l = \sum_{j=1}^{l-1} (K_j - 1)\, S_j(n, \mathbf{k}, N, K_j, \dots, K_r) + R_l(n, N, K_l, \dots, K_r)
$$

that annihilate $F$, with $P_{r+1}$ the certificate recurrence. The step from $P_l$ to $P_{l+1}$ divides $R_l$ by $K_l - 1$. What makes it work in general is the identity

$$
k(K - 1) S = (K - 1)(k - 1) S - S,
$$

by which left-multiplying by a falling factorial $k_l^{\underline{i}}$ turns a remainder divisible by $(K_l - 1)^i$ into one that is not, so the division never has to stop at a trivial remainder. The source attributes the gap this fills to the original proof of the fundamental theorem.

Summing the certificate recurrence is what makes it useful: the delta parts telescope, and only the principal part, which is free of $\mathbf{k}$, survives, so it becomes a recurrence for the sum. Applied to a proper hypergeometric term, whose $\mathbf{k}$-free recurrence Sister Celine's technique provides, the theorem gives the [Wilf–Zeilberger fundamental theorem for multivariate hypergeometric sums](multivariate-wz-fundamental-theorem.md), which the source states as its Corollary 3.3: every proper hypergeometric function satisfies a nontrivial certificate recurrence in $n$ with delta parts in $\mathbf{k}$.

Algorithmically each division is a sequence of additions, since $\sum_{j=0}^{J} a_j K^j = (K-1) \sum_{j=0}^{J-1} \sum_{i=j+1}^{J} a_i K^j + \sum_{j=0}^{J} a_j$. When no remainder vanishes, the principal part obtained from $\sum_{i, \mathbf{j}} a_{i, \mathbf{j}} N^i \mathbf{K}^{\mathbf{j}}$ is $\sum_i \bigl(\sum_{\mathbf{j}} a_{i, \mathbf{j}}\bigr) N^i$, independent of the order of the divisions.

## Depends on

- [Structure sets and the associated polynomial of a multivariate proper hypergeometric term](structure-sets-and-the-associated-polynomial.md)
- [Sister Celine's theorem on k-free recurrences for proper hypergeometric terms](../wilf-zeilberger-creative-telescoping/sister-celine-k-free-recurrence-existence.md)
- [Wilf–Zeilberger fundamental theorem for multivariate hypergeometric sums](multivariate-wz-fundamental-theorem.md)

## Sources

- K. Wegschaider, *Computer Generated Proofs of Binomial Multi-Sum Identities*, Diploma Thesis, RISC, Johannes Kepler University Linz, May 1997, [PDF](http://www.risc.uni-linz.ac.at/people/ppaule/theses/msc_wegschaider.pdf), Section 3.2, Theorem 3.2 with its proof and Corollary 3.3, and the remarks following them.
