# Closed form of the multistate NCF recursion

This page relates the closed-form count of multistate nested canalizing functions over a prime field $\mathbb{F}_p$ to a nonlinear recursion for the same count. It asks how the terms of that recursion are expressed by the closed form.

**Setting.** Let $\mathbb{F}_p=\{0,1,\dots,p-1\}$ with its natural order, $p$ prime, with addition and multiplication modulo $p$. A proper subset $S\subsetneq\mathbb{F}_p$ is an *interval* if $S=\{0,\dots,j\}$ or $S^c=\{0,\dots,j\}$ for some $0\le j<p-1$. Fix a permutation $\sigma$ of $\{1,\dots,n\}$, intervals $S_1,\dots,S_n$, and outputs $b_1,\dots,b_{n+1}\in\mathbb{F}_p$ with $b_n\ne b_{n+1}$. A function $f:\mathbb{F}_p^n\to\mathbb{F}_p$ is **nested canalizing** (NCF) in the order $x_{\sigma(1)},\dots,x_{\sigma(n)}$ if

$$f(x)=b_k\quad\text{when } x_{\sigma(1)}\notin S_1,\dots,x_{\sigma(k-1)}\notin S_{k-1},\ x_{\sigma(k)}\in S_k\qquad(1\le k\le n),$$

and $f(x)=b_{n+1}$ when $x_{\sigma(j)}\notin S_j$ for all $j$. The function $f$ is nested canalizing if it is so in some order, with some intervals and outputs. Let $|\mathrm{NCF}(n)|$ be the number of nested canalizing functions $\mathbb{F}_p^n\to\mathbb{F}_p$. For $n\ge2$ it has the closed form

$$|\mathrm{NCF}(n)|=2^{n-1}p(p-2)\sum_{r=2}^{n}(p-1)^{n+r-1}\!\!\sum_{\substack{k_1+\cdots+k_{r-1}=n-1\\k_i\ge1}}\!\!\binom{n}{k_1,\dots,k_{r-1}}+2^np\sum_{r=1}^{n-1}(p-1)^{n+r}\!\!\sum_{\substack{k_1+\cdots+k_r=n\\k_i\ge1,\ k_r\ge2}}\!\!\binom{n}{k_1,\dots,k_r},$$

where $\binom{n}{k_1,\dots,k_m}=\frac{n!}{k_1!\cdots k_m!}$ ([Closed-form count of multistate NCFs](closed-form-count-of-multistate-ncfs.md)).

**Theorem.** Consider the closed form of $|\mathrm{NCF}(n)|$ above. It also solves in closed form the nonlinear recursion $a_2=4(p-1)^4$, $a_n=\sum_{r=2}^{n-1}\binom{n}{r-1}2^{r-1}(p-1)^ra_{n-r+1}+2^{n-1}(p-1)^{n+1}(2+n(p-2))$ for $n\ge3$, via $|\mathrm{NCF}(n)|=p\,a_n$.

## Sources

- Claus Kadelka, Yuan Li, Jack Kuipers, John O. Adeyeye and Reinhard Laubenbacher, "Multistate nested canalizing functions and their networks", Theoretical Computer Science 675 (2017), 1–14, <https://doi.org/10.1016/j.tcs.2017.01.031>; numbering as in arXiv:1304.3707: Corollary 3.8.
