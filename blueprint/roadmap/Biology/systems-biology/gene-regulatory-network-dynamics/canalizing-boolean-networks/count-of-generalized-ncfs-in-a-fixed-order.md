# Count of generalized NCFs in a fixed order

This page is about a closed formula for generalized nested canalizing functions over a finite field $\mathbb{F}_q$. It asks how many functions are nested canalizing in one fixed order of the variables, when the canalizing input sets may be any proper subsets.

**Setting.** Let $\mathbb{F}_q$ be a finite field with $q$ elements, $q$ a power of a prime. A *proper subset* here is a subset $S$ with $\emptyset\ne S\ne\mathbb{F}_q$. Fix a permutation $\sigma$ of $\{1,\dots,n\}$, proper subsets $S_1,\dots,S_n$ of $\mathbb{F}_q$, and outputs $b_1,\dots,b_{n+1}\in\mathbb{F}_q$ with $b_n\ne b_{n+1}$. A function $f:\mathbb{F}_q^n\to\mathbb{F}_q$ is **nested canalizing** (NCF) in the order $x_{\sigma(1)},\dots,x_{\sigma(n)}$ if

$$f(x)=b_k\quad\text{when } x_{\sigma(1)}\notin S_1,\dots,x_{\sigma(k-1)}\notin S_{k-1},\ x_{\sigma(k)}\in S_k\qquad(1\le k\le n),$$

and $f(x)=b_{n+1}$ when $x_{\sigma(j)}\notin S_j$ for all $j$. The NCFs with a *fixed* variable order $\sigma$ are the functions that are nested canalizing in the order $x_{\sigma(1)},\dots,x_{\sigma(n)}$, with some proper subsets and outputs. Call two functions permutation equivalent if they differ by a permutation of the variables, that is, $f(x_1,\dots,x_n)=g(x_{\tau(1)},\dots,x_{\tau(n)})$ for some permutation $\tau$.

**Theorem.** For $n\ge2$, the formula $N = 2^{n-1}(q-1)q^n(2^{q-1}-1)^n$ counts nested canalizing functions with a *fixed* variable order: for each permutation $\sigma$ of $\{1,\dots,n\}$, exactly $N$ functions $\mathbb{F}_q^n\to\mathbb{F}_q$ are nested canalizing in the order $x_{\sigma(1)},\dots,x_{\sigma(n)}$.

So $N$ counts functions in a fixed order, not permutation equivalence classes (which are strictly fewer — e.g., 6 rather than 8 for $q=2, n=2$). For $q=2$, $n=2$, all 8 NCFs are nested canalizing in the order $x_1,x_2$, and under permutation equivalence they form 6 classes.

## Expansion

Dropping the multinomial factor, that is, fixing the variable order, counts the NCFs that are nested canalizing in that order. The identity $\sum_{k_1+\cdots+k_r=n,\ k_i\ge s_i}1=\binom{r+n-s-1}{r-1}$, where $s=s_1+\cdots+s_r\le n$, then collapses the sums into the closed form.

## Sources

- Claus Kadelka, Yuan Li, Jack Kuipers, John O. Adeyeye and Reinhard Laubenbacher, "Multistate nested canalizing functions and their networks", Theoretical Computer Science 675 (2017), 1–14, <https://doi.org/10.1016/j.tcs.2017.01.031>; numbering as in arXiv:1304.3707: the proof of Theorem 4.2.
