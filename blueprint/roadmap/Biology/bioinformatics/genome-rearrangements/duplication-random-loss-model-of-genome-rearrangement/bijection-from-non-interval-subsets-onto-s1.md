# Bijection from non-interval subsets onto S1

The minimal permutations with d descents of size d+2 fall into two kinds. This page concerns the first kind, and how its permutations correspond to the non-interval subsets of {1,…,d+1}.

**Setting.** A permutation of size $n$ is a bijective map $\sigma$ from $\{1,\dots,n\}$ to itself, written as the word $\sigma_1\sigma_2\cdots\sigma_n$. A descent (resp. ascent) of $\sigma$ is a position $i$, $1 \le i \le n-1$, with $\sigma_i > \sigma_{i+1}$ (resp. $\sigma_i < \sigma_{i+1}$). $\pi$ is a pattern of $\sigma$ ($\pi \prec \sigma$) if some subsequence of $\sigma$ is order-isomorphic to $\pi$. A permutation $\sigma$ is *minimal with $d$ descents* if it has $d$ descents and no pattern $\pi \prec \sigma$ with $\pi \ne \sigma$ has $d$ descents. Let $d \ge 1$. A minimal permutation $\sigma$ with $d$ descents of size $d+2$ has exactly one ascent, at some position $i$. Its *first sequence of descents* is $\sigma_1\cdots\sigma_i$, and the *top of its ascent* is $\sigma_{i+1}$. An *interval* of integers is a set $\{j, j+1, \dots, k\}$ with $j \le k$. The two kinds of these permutations are as follows. $S^1$ is the set of those whose top of the ascent is $d+2$ and whose first sequence of descents is not made of consecutive values, that is, $\{\sigma_1,\dots,\sigma_i\}$ is not an interval. $S^2$ is the set of all the others. A *non-interval subset* of $\{1,\dots,d+1\}$ is a non-empty subset that is not an interval, and $\mathcal{NI}$ is the set of these subsets. For $s \in \mathcal{NI}$, let $w = \{1,\dots,d+1\} \setminus s$, and let $\Phi^1(s)$ be the word made of the elements of $s$ in decreasing order, followed by $d+2$, followed by the elements of $w$ in decreasing order.

**Proposition.** Let $d \ge 1$ and consider the minimal permutations with $d$ descents of size $d+2$. Of the two explicit bijections onto the two kinds of such permutations, the first is $\Phi^1$: it is a bijection from $\mathcal{NI}$ onto $S^1$.

## Expansion

At size $d+2$ there is exactly one ascent (a permutation of size $n$ with $d$ descents has $n-1-d$ ascents) and the configurations are indexed by non-interval subsets.

## Sources

- Mathilde Bouvel and Elisa Pergola, "Posets and permutations in the duplication-loss model: minimal permutations with d descents", arXiv:0806.1494 (2008), Section 4 (proof of Theorem 6 by bijection, construction of the bijection $\Phi^1$), <https://doi.org/10.48550/arXiv.0806.1494>. Published version: Theoretical Computer Science 411 (2010) 2487–2501, <https://doi.org/10.1016/j.tcs.2010.03.008>.
