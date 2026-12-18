# Biau-Devroye-Lugosi consistency of random forests and averaging classifiers

Voting over consistent randomized classifiers is consistent; purely random forests and bagged nearest neighbors are universally consistent, while trees grown to purity can make averaging necessary or insufficient.

**Theorem (Biau–Devroye–Lugosi).** Let $(X,Y)\in\mathbb R^d\times\{0,1\}$ and let $g_n(x,Z)$ be a randomized classifier depending on the data and an independent randomization $Z$. For $m\ge1$ let $g_n^{(m)}$ be the majority vote of $m$ independent copies of $g_n(\cdot,Z)$ (ties to label $0$), and define the averaged classifier directly by

$$
\bar g_n(x)=\mathbf 1\{\mathbb P_Z(g_n(x,Z)=1)>1/2\}.
$$

1. If $g_n$ is consistent, $\mathbb E\,L(g_n)\to L^*$, then $g_n^{(m)}$ is consistent for every fixed $m$, and $\bar g_n$ is consistent.
2. The purely random forest, in which each tree recursively splits a uniformly chosen cell at a uniform point of a uniformly chosen coordinate $k_n$ times independently of the data, is universally consistent if $k_n\to\infty$ and $k_n/n\to0$.
3. The bagged 1-nearest-neighbor rule, with bootstrap (or subsample) size $q_n$, is universally consistent if $q_n\to\infty$ and $q_n/n\to0$.
4. There are distributions for which a tree classifier grown until each cell is pure is not consistent while its averaged version is, and distributions for which averaging an inconsistent rule leaves it inconsistent.

## Expansion

Part 1: compare excess risks rather than pointwise limits — the conditional excess risk of $\bar g_n$ (and of $g_n^{(m)}$) at $x$ is at most a constant times that of $g_n$, because the vote errs only where the randomized rule errs with conditional probability at least $1/2$ (or, for finite $m$, with probability controlled by a binomial tail); integrate. No convergence of finite votes to $\bar g_n$ is used, since at points where $\mathbb P_Z(g_n(x,Z)=1)=1/2$ the votes need not converge. Part 2: verify partition-rule conditions for the random tree. Part 3: write bagged 1-NN as a weighted nearest-neighbor rule and check Stone's conditions. Part 4: explicit counterexamples.

## Depends on

- [Bayes optimality, kernel version](../../pac-learning/bayes-optimal-predictor/error-binary-bayes-classifier-le.md)

## Proof depends on

- [Bayes optimality, kernel version](../../pac-learning/bayes-optimal-predictor/error-binary-bayes-classifier-le.md)

## Sources

- G. Biau, L. Devroye and G. Lugosi, *Consistency of random forests and other averaging classifiers*, Journal of Machine Learning Research 9 (2008), Proposition 1 and the main theorems. [https://jmlr.org/papers/v9/biau08a.html](https://jmlr.org/papers/v9/biau08a.html)
