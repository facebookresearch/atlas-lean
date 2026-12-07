# Count of generalized NCFs over a finite field

This page counts the nested canalizing functions over a finite field $\mathbb{F}_q$ in $n$ variables when the canalizing input sets may be any proper subsets. It asks how this count follows from the count over a prime field with interval input sets.

**Setting.** Let $\mathbb{F}_q$ be a finite field with $q$ elements, $q$ a power of a prime. A *proper subset* here is a subset $S$ with $\emptyset\ne S\ne\mathbb{F}_q$, so there are $2^q-2$ proper subsets. Fix a permutation $\sigma$ of $\{1,\dots,n\}$, proper subsets $S_1,\dots,S_n$ of $\mathbb{F}_q$, and outputs $b_1,\dots,b_{n+1}\in\mathbb{F}_q$ with $b_n\ne b_{n+1}$. A function $f:\mathbb{F}_q^n\to\mathbb{F}_q$ is **nested canalizing** (NCF) in the order $x_{\sigma(1)},\dots,x_{\sigma(n)}$ if

$$f(x)=b_k\quad\text{when } x_{\sigma(1)}\notin S_1,\dots,x_{\sigma(k-1)}\notin S_{k-1},\ x_{\sigma(k)}\in S_k\qquad(1\le k\le n),$$

and $f(x)=b_{n+1}$ when $x_{\sigma(j)}\notin S_j$ for all $j$. The function $f$ is nested canalizing if it is so in some order, with some proper subsets and outputs. Over a prime field $\mathbb{F}_p=\{0,1,\dots,p-1\}$ with its natural order, the same definition with *intervals* in place of proper subsets (sets $S$ with $S=\{0,\dots,j\}$ or $S^c=\{0,\dots,j\}$ for some $0\le j<p-1$, of which there are $2(p-1)$) gives, for $n\ge2$, the count of NCFs below ([Closed-form count of multistate NCFs](closed-form-count-of-multistate-ncfs.md)). It is written here with the factor $(2(p-1))^n$ for the choice of the $n$ intervals:

$$|\mathrm{NCF}(n)|=\tfrac12p(p-2)(2(p-1))^n\sum_{r=2}^{n}(p-1)^{r-1}\!\!\sum_{\substack{k_1+\cdots+k_{r-1}=n-1\\k_i\ge1}}\!\!\binom{n}{k_1,\dots,k_{r-1}}+p(2(p-1))^n\sum_{r=1}^{n-1}(p-1)^{r}\!\!\sum_{\substack{k_1+\cdots+k_r=n\\k_i\ge1,\ k_r\ge2}}\!\!\binom{n}{k_1,\dots,k_r},$$

where $\binom{n}{k_1,\dots,k_m}=\frac{n!}{k_1!\cdots k_m!}$.

**Theorem.** For $n\ge2$ and functions $\mathbb{F}_q^n\to\mathbb{F}_q$ with arbitrary proper subsets as canalizing input sets, the count is obtained by replacing $p\to q$ and the $2(p-1)$ intervals by the $2^q-2$ proper subsets in the count over $\mathbb{F}_p$ above. So the number of NCFs over $\mathbb{F}_q$ in $n$ variables is

$$2^{n-1}q(q-2)(2^{q-1}-1)^{n}\sum_{r=2}^{n}(q-1)^{r-1}\!\!\sum_{\substack{k_1+\cdots+k_{r-1}=n-1\\k_i\ge1}}\!\!\binom{n}{k_1,\dots,k_{r-1}}+2^nq(2^{q-1}-1)^n\sum_{r=1}^{n-1}(q-1)^{r}\!\!\sum_{\substack{k_1+\cdots+k_r=n\\k_i\ge1,\ k_r\ge2}}\!\!\binom{n}{k_1,\dots,k_r}.$$

## Sources

- Claus Kadelka, Yuan Li, Jack Kuipers, John O. Adeyeye and Reinhard Laubenbacher, "Multistate nested canalizing functions and their networks", Theoretical Computer Science 675 (2017), 1–14, <https://doi.org/10.1016/j.tcs.2017.01.031>; numbering as in arXiv:1304.3707: Corollary 4.2.
