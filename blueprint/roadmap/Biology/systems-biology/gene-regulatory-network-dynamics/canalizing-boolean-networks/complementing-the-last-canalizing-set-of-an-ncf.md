# Complementing the last canalizing set of an NCF

This page is about the data that describe a multistate nested canalizing function over $\mathbb{F}_p$ in a given variable order. It asks whether a change of the last canalizing input set and of the last two canalized outputs can describe the same function.

**Setting.** Let $\mathbb{F}_p=\{0,1,\dots,p-1\}$ with its natural order, $p$ prime. A proper subset $S\subsetneq\mathbb{F}_p$ is an *interval* if $S=\{0,\dots,j\}$ or $S^c=\{0,\dots,j\}$ for some $0\le j<p-1$, so $S^c$ is an interval whenever $S$ is. Fix a permutation $\sigma$ of $\{1,\dots,n\}$, intervals $S_1,\dots,S_n$, and outputs $b_1,\dots,b_{n+1}\in\mathbb{F}_p$ with $b_n\ne b_{n+1}$. A function $f:\mathbb{F}_p^n\to\mathbb{F}_p$ is **nested canalizing** (NCF) in the order $x_{\sigma(1)},\dots,x_{\sigma(n)}$ with *canalizing input sets* $(S_1,\dots,S_n)$ and *canalized outputs* $\beta=(b_1,\dots,b_{n+1})$ if

$$f(x)=b_k\quad\text{when } x_{\sigma(1)}\notin S_1,\dots,x_{\sigma(k-1)}\notin S_{k-1},\ x_{\sigma(k)}\in S_k\qquad(1\le k\le n),$$

and $f(x)=b_{n+1}$ when $x_{\sigma(j)}\notin S_j$ for all $j$.

**Proposition.** Let $f:\mathbb{F}_p^n\to\mathbb{F}_p$. In the same variable order, replacing $S_n$ by $S_n^c$ and swapping $b_n,b_{n+1}$ leaves $f$ unchanged: $f$ is nested canalizing in the order $x_{\sigma(1)},\dots,x_{\sigma(n)}$ with canalizing input sets $(S_1,\dots,S_n)$ and canalized outputs $\beta=(b_1,\dots,b_{n+1})$ iff it is nested canalizing in that order with canalizing input sets $(S_1,\dots,S_{n-1},S_n^c)$ and canalized outputs $\beta'=(b_1,\dots,b_{n-1},b_{n+1},b_n)$.

So an NCF does not determine its canalized outputs. Because $b_n\ne b_{n+1}$, the outputs $\beta$ and $\beta'$ of the same function in the same variable order are different, so two descriptions of one NCF need not satisfy $\beta=\beta'$.

## Sources

- Claus Kadelka, Yuan Li, Jack Kuipers, John O. Adeyeye and Reinhard Laubenbacher, "Multistate nested canalizing functions and their networks", Theoretical Computer Science 675 (2017), 1–14, <https://doi.org/10.1016/j.tcs.2017.01.031>; numbering as in arXiv:1304.3707: Proposition 2.5.
