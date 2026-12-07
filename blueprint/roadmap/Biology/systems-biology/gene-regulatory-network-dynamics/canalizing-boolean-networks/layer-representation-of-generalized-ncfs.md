# Layer representation of generalized NCFs

This page takes nested canalizing functions from prime fields with interval input sets to any finite field, where the canalizing input sets may be any proper subsets. It asks whether these generalized functions still have a polynomial form built from nested products of indicator functions.

**Setting.** Let $\mathbb{F}_q$ be a finite field with $q$ elements, $q$ a power of a prime. A *proper subset* here is a subset $S$ with $\emptyset\ne S\ne\mathbb{F}_q$. Fix a permutation $\sigma$ of $\{1,\dots,n\}$, proper subsets $S_1,\dots,S_n$ of $\mathbb{F}_q$, and outputs $b_1,\dots,b_{n+1}\in\mathbb{F}_q$ with $b_n\ne b_{n+1}$. A function $f:\mathbb{F}_q^n\to\mathbb{F}_q$ is **nested canalizing** (NCF) in the order $x_{\sigma(1)},\dots,x_{\sigma(n)}$ if

$$f(x)=b_k\quad\text{when } x_{\sigma(1)}\notin S_1,\dots,x_{\sigma(k-1)}\notin S_{k-1},\ x_{\sigma(k)}\in S_k\qquad(1\le k\le n),$$

and $f(x)=b_{n+1}$ when $x_{\sigma(j)}\notin S_j$ for all $j$. The function $f$ is nested canalizing if it is so in some order, with some proper subsets and outputs. Let $Q_S(x)=0$ for $x\in S$ and $Q_S(x)=1$ for $x\in S^c$.

**Theorem.** Over any finite field $\mathbb{F}_q$, allow the canalizing input sets to be arbitrary proper subsets. Then for $n\ge2$, $f:\mathbb{F}_q^n\to\mathbb{F}_q$ is nested canalizing iff it can be written as

$$f=M_1\Big(M_2\big(\cdots\big(M_{r-1}(B_{r+1}M_r+B_r)+B_{r-1}\big)\cdots\big)+B_2\Big)+B_1,$$

where $M_i=\prod_{j=1}^{k_i}Q_{S_{i_j}}(x_{i_j})$, with proper subsets $S_{i_j}$ of $\mathbb{F}_q$, are products of indicators over disjoint variable sets that partition $\{1,\dots,n\}$ ($k_i\ge1$, $k_1+\cdots+k_r=n$), $B_1\in\mathbb{F}_q$, $B_2,\dots,B_{r+1}\ne0$, and $B_{r+1}+B_r\ne0$ whenever $k_r=1$. This form is unique up to the order of the factors in each $M_i$ and, when $k_r=1$ and $M_r=Q_S(x_m)$, up to replacing $S,B_{r+1},B_r$ by $S^c,-B_{r+1},B_r+B_{r+1}$. In particular the layer number $r$ and the variable sets of $M_1,\dots,M_r$ are determined by $f$.

## Expansion

The source states the form as unique without exception. But when $k_r=1$, $B_{r+1}Q_S+B_r=-B_{r+1}Q_{S^c}+(B_r+B_{r+1})$, and both sides meet all the conditions. For example, over $\mathbb{F}_3$, $Q_{\{0\}}(x_1)(Q_{\{0\}}(x_2)+1)=Q_{\{0\}}(x_1)(2Q_{\{1,2\}}(x_2)+2)$.

## Sources

- Claus Kadelka, Yuan Li, Jack Kuipers, John O. Adeyeye and Reinhard Laubenbacher, "Multistate nested canalizing functions and their networks", Theoretical Computer Science 675 (2017), 1–14, <https://doi.org/10.1016/j.tcs.2017.01.031>; numbering as in arXiv:1304.3707: Theorem 4.1.
