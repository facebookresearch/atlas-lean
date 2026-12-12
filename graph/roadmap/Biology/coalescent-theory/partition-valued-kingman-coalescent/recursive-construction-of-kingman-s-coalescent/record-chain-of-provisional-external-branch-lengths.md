# Record chain of provisional external branch lengths in Kingman's coalescent

**Setting.** Let $(C_{n,j})_{n > j \ge 1}$ be independent exponential random variables of rate $1$, the rate at which a given pair of lineages merges in Kingman's coalescent. Build edges recursively. Edge $1$ is present at every height. For $n \ge 2$, edge $n$ is present from height $0$ up to its *attachment height* $L_n$, defined as follows. Edge $n$ runs the clock $C_{n,j}$ against each older edge $j < n$: the clock $C_{n,j}$ can only attach edge $n$ to edge $j$ if edge $j$ is still present at height $C_{n,j}$, that is, if $j = 1$ or $C_{n,j} < L_j$. Edge $n$ attaches at the smallest such height,

$$L_n = \min\bigl(\{C_{n,1}\} \cup \{C_{n,j} : 2 \le j < n,\ C_{n,j} < L_j\}\bigr),$$

so $L_2 = C_{2,1}$. $L_n$ is the provisional external branch length of individual $n$.

*Records.* Let $A_1$ be the least $n \ge 2$ at which $L_n$ is largest among $(L_m)_{m \ge 2}$, and recursively let $A_{i+1}$ be the least $n > A_i$ at which $L_n$ is largest among $(L_m)_{m > A_i}$; if a set of lengths has no largest element, its first index is taken instead. Let

$$R_i = 1 + \#\{\, 2 \le j < A_i : L_j > L_{A_i} \,\},$$

the number of earlier lengths strictly larger than $L_{A_i}$, plus one.

**Theorem.** Almost surely $R_1 = 1$ and, for every $i \ge 1$,

$$R_i < A_i, \qquad R_i < R_{i+1} \le A_i < A_{i+1}.$$

For every $n \ge 2$,

$$\mathbb P(A_1 = n) = \frac{2}{n(n+1)}, \qquad \mathbb P(A_1 \ge n) = \frac{2}{n}.$$

Moreover there is a Markov transition kernel $\kappa$ on pairs of natural numbers such that $(R_i, A_i)_{i \ge 1}$ is a time-homogeneous Markov chain with transition kernel $\kappa$, started from the law of $(R_1, A_1)$, and for all integers $1 \le r < a$, writing $(R', A')$ for a pair drawn from $\kappa((r,a), \cdot)$:

- for $1 \le x \le a - r$,

$$\mathbb P(R' \ge r + x) = \frac{\binom{2a-1}{a-r-x}}{\binom{2a-1}{a-r-1}},$$

  and $\mathbb P(R' \ge r + x) = 1$ for $x = 0$ and $0$ for $x > a - r$;
- for $r < r' \le a$ and $y \ge 1$,

$$\mathbb P(R' = r',\ A' \ge a + y) = \mathbb P(R' = r')\ \frac{a + r'}{a + r' + y - 1}.$$

## Remarks

The source builds the coalescent from the lengths: given the coalescent $\Pi^n$ of the first $n$ individuals, individual $n+1$ attaches at a rate equal to the current number of blocks $|\Pi^n(t)|$, so that $L_{n+1}$ exceeds $t$ with conditional probability $\exp\bigl(-\int_0^t |\Pi^n(s)|\,ds\bigr)$, and it joins a uniformly chosen block (Eq. (2.1) and Definition 1, §2). It states that this recursion produces Kingman's coalescent (§2). The statement above uses an equivalent clock description of the lengths and asserts neither equivalence.

Its Theorem 2 (§3) is a scaling limit. Let $\xi_0, X_1, \eta_1, X_2, \eta_2, \dots$ be independent, $\xi_0$ and every $X_i$ exponential of rate $1$ and every $\eta_i$ uniform on $(0,1)$, and put $\xi_i = (\xi_{i-1} + X_i)\,\eta_i$. As $n \to \infty$, the finite-dimensional distributions of $\bigl(R_{n+1+i}^2 / A_{n+1+i},\ A_{n+i}/A_{n+1+i}\bigr)_{i \ge 1}$ converge to those of $(\xi_i, \eta_i)_{i \ge 1}$, a stationary Markov chain in which every $\xi_i$ is exponential of rate $1$; the density of $(\xi_1,\eta_1)$ is $\frac{s}{t^2}e^{-s/t}$ on $s \ge 0$, $0 < t < 1$ (Eq. (3.7)).

The lengths themselves are not a Markov chain, since the law of $L_n$ depends on all the earlier lengths and not only on $L_{n-1}$ (§2, after Definition 1), though $(R, A)$ is one. The records are almost surely well defined because Kingman's coalescent has finitely many blocks at every positive time, which makes the largest length finite and attained.

## Expansion

The proof uses Aldous's construction of Kingman's coalescent from a sequence of i.i.d. points in which the attachment of individual $n+1$ is encoded by the relative order of fresh uniform variables, so record-type statistics of $(L_n)$ reduce to exchangeable combinatorics. Summing the law of $A_1$ gives $\mathbb P(A_1 \ge n) = 2/n$, so the index of the longest provisional external branch has a heavy tail. The scaling limit shows records arrive geometrically, with $A_{i}/A_{i+1}$ asymptotically uniform.

## Sources

- Linglong Yuan, "On a Markov chain related to the individual lengths in the recursive construction of Kingman’s coalescent", ALEA Lat. Am. J. Probab. Math. Stat. 21 (2024), 725, <https://doi.org/10.30757/ALEA.v21-28>. Numbering follows the arXiv version, arXiv:2310.14882 (2023): Section 2 (recursive construction), Section 3 (the records (3.2) and Theorems 1 and 2), <https://doi.org/10.48550/arXiv.2310.14882>.
