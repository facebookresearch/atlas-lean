# Prange's information-set decoding success probability

In Prange's plain information-set decoding algorithm for binary syndrome decoding $\mathrm{SD}(n, k, t)$, each random $k$-element subset avoids a fixed weight-$t$ error vector with probability $\binom{n - t}{k} / \binom{n}{k} = \binom{n - k}{t} / \binom{n}{t}$.

Let $1 \le k < n$ and $0 \le t \le n - k$, and set $r = n - k$. Let $H \in \mathbb{F}_2^{r \times n}$ be a parity-check matrix and $s = H e^{\mathsf T} \in \mathbb{F}_2^r$ for an error vector $e \in \mathbb{F}_2^n$ of Hamming weight $\mathrm{wt}_H(e) = t$. In one iteration of Prange's algorithm, sample a uniformly random $k$-element subset $I \subseteq \{1, \dots, n\}$ with complement $J = I^c$ of size $r$, check whether the $r \times r$ submatrix $H_J$ is invertible, and if so compute $e_J = H_J^{-1} s$ and accept if $\mathrm{wt}_H(e_J) = t$ (extending by zero on $I$).

1. The event $\mathrm{supp}(e) \subseteq J$ (equivalently $e_I = 0$) has exact probability

$$
p_{\mathrm{Prange}}(n, k, t) = \frac{\binom{n - t}{k}}{\binom{n}{k}} = \frac{\binom{n - k}{t}}{\binom{n}{t}} > 0.
$$

2. Whenever $H_J$ is invertible and $e_I = 0$, the vector $e_J = H_J^{-1} s$ equals the exact restriction of $e$ to $J$ and the iteration recovers $e$.
## Proof sketch

There are $\binom{n}{k}$ equally likely $k$-element subsets $I \subseteq \{1, \dots, n\}$, and exactly $\binom{n - t}{k}$ of them are disjoint from the $t$-element support $\mathrm{supp}(e)$. Expanding factorials gives $\binom{n-t}{k}/\binom{n}{k} = \binom{n-k}{t}/\binom{n}{t}$. When $e_I = 0$, $s = H e^{\mathsf T} = H_J e_J^{\mathsf T}$, so invertibility of $H_J$ yields $H_J^{-1} s = e_J$ uniquely with Hamming weight $t$. For uniformly random $H \in \mathbb{F}_2^{r \times n}$, invertibility of $H_J$ occurs with probability $\prod_{i=1}^r (1 - 2^{-i}) > 0.288$ independently of $J$ and $e$, yielding the average per-iteration success probability below.

## Expansion

Derived here, not stated in the cited sources: one iteration costs $O(r^2 n)$ bit operations, and

averaged jointly over a uniformly random matrix $H \in \mathbb{F}_2^{r \times n}$ and a uniformly random $k$-subset $I$, the single-iteration recovery probability equals

$$
p_{\mathrm{Prange}}(n, k, t) \cdot \prod_{i=1}^r (1 - 2^{-i}) > 0.288 \cdot p_{\mathrm{Prange}}(n, k, t),
$$

whereas for a fixed matrix $H$ the iteration succeeds with probability equal to the fraction of $k$-subsets $I$ avoiding $\mathrm{supp}(e)$ for which $H_{I^c}$ is invertible.

## Depends on

- [Binary syndrome decoding and Goppa code indistinguishability](syndrome-decoding-problem.md)
- [Existence of the reduced row echelon form](../../../../../../LinearAlgebra/matrix-decompositions/gaussian-elimination-and-row-echelon-form/exists-is-reduced-row-echelon-row-equiva.md)

## Proof depends on

- [Binary syndrome decoding and Goppa code indistinguishability](syndrome-decoding-problem.md)
- [Existence of the reduced row echelon form](../../../../../../LinearAlgebra/matrix-decompositions/gaussian-elimination-and-row-echelon-form/exists-is-reduced-row-echelon-row-equiva.md)

## Sources

- E. Prange, "The use of information sets in decoding cyclic codes", *IRE Transactions on Information Theory* 8(5), 1962, pp. 5–9 ([DOI 10.1109/tit.1962.1057777](https://doi.org/10.1109/tit.1962.1057777)).
- A. Becker, A. Joux, A. May, and A. Meurer, "Decoding Random Binary Linear Codes in $2^{n/20}$: How $1 + 1 = 0$ Improves Information Set Decoding", *EUROCRYPT 2012*, LNCS 7237, Section 2 ([DOI 10.1007/978-3-642-29011-4_31](https://doi.org/10.1007/978-3-642-29011-4_31)).
