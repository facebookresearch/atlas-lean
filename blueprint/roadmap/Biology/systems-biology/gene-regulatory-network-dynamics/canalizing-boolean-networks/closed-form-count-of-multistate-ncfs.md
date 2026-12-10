# Closed-form count of multistate NCFs

This page counts the multistate nested canalizing functions over a prime field $\mathbb{F}_p$ with interval canalizing input sets, for a given number $n$ of variables. The count is a sum over the ways to split the variables into layers.

**Setting.** Let $\mathbb{F}_p=\{0,1,\dots,p-1\}$ with its natural order, $p$ prime, with addition and multiplication modulo $p$. A proper subset $S\subsetneq\mathbb{F}_p$ is an *interval* if $S=\{0,\dots,j\}$ or $S^c=\{0,\dots,j\}$ for some $0\le j<p-1$, so there are $2(p-1)$ intervals. Fix a permutation $\sigma$ of $\{1,\dots,n\}$, intervals $S_1,\dots,S_n$, and outputs $b_1,\dots,b_{n+1}\in\mathbb{F}_p$ with $b_n\ne b_{n+1}$. A function $f:\mathbb{F}_p^n\to\mathbb{F}_p$ is **nested canalizing** (NCF) in the order $x_{\sigma(1)},\dots,x_{\sigma(n)}$ if

$$f(x)=b_k\quad\text{when } x_{\sigma(1)}\notin S_1,\dots,x_{\sigma(k-1)}\notin S_{k-1},\ x_{\sigma(k)}\in S_k\qquad(1\le k\le n),$$

and $f(x)=b_{n+1}$ when $x_{\sigma(j)}\notin S_j$ for all $j$. The function $f$ is nested canalizing if it is so in some order, with some intervals and outputs. Let $\mathrm{NCF}(n)$ be the set of nested canalizing functions $\mathbb{F}_p^n\to\mathbb{F}_p$, and $|\mathrm{NCF}(n)|$ its size. For positive integers $k_1,\dots,k_m$, let $\binom{n}{k_1,\dots,k_m}=\frac{n!}{k_1!\cdots k_m!}$.

**Theorem.** For $n\ge2$ the number of NCFs over $\mathbb{F}_p$ in $n$ variables is

$$|\mathrm{NCF}(n)|=2^{n-1}p(p-2)\sum_{r=2}^{n}(p-1)^{n+r-1}\!\!\sum_{\substack{k_1+\cdots+k_{r-1}=n-1\\k_i\ge1}}\!\!\binom{n}{k_1,\dots,k_{r-1}}+2^np\sum_{r=1}^{n-1}(p-1)^{n+r}\!\!\sum_{\substack{k_1+\cdots+k_r=n\\k_i\ge1,\ k_r\ge2}}\!\!\binom{n}{k_1,\dots,k_r}.$$

For $p=2$ this reduces to the Boolean counts $8,64,736$ for $n=2,3,4$. For $p=3$ it gives $192,5568,219648$, and for $p=5$ it gives $5120,547840,78561280$.

## Expansion

Of the functions $bQ_S+a$ with $a,b\ne0$, where $Q_S(x)=0$ for $x\in S$ and $Q_S(x)=1$ for $x\in S^c$, exactly $(p-1)^2(p-2)$ are not of the form $cQ_{S'}$. For $k\ge2$, the $2^k(p-1)^{k+2}$ functions $b\prod_jQ_{S_j}(x_j)+a$ with $a,b\ne0$ are all distinct. Counting choices layer by layer, with multinomial coefficients for assigning variables to layers, gives the count.

## Sources

- Claus Kadelka, Yuan Li, Jack Kuipers, John O. Adeyeye and Reinhard Laubenbacher, "Multistate nested canalizing functions and their networks", Theoretical Computer Science 675 (2017), 1–14, <https://doi.org/10.1016/j.tcs.2017.01.031>; numbering as in arXiv:1304.3707: Corollary 3.7. The paper prints $219468$ for $p=3$, $n=4$; evaluating its closed-form formula gives $219648$.
