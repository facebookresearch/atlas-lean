# Layer number from canalized outputs of an NCF

This page is about the layers of a multistate nested canalizing function over $\mathbb{F}_p$ and its layer number. It asks in which variable orders such a function can be nested canalizing, and how its number of layers can be found from its canalized output values alone.

**Setting.** Let $\mathbb{F}_p=\{0,1,\dots,p-1\}$ with its natural order, $p$ prime, with addition and multiplication modulo $p$. A proper subset $S\subsetneq\mathbb{F}_p$ is an *interval* if $S=\{0,\dots,j\}$ or $S^c=\{0,\dots,j\}$ for some $0\le j<p-1$. Fix a permutation $\sigma$ of $\{1,\dots,n\}$, intervals $S_1,\dots,S_n$, and outputs $b_1,\dots,b_{n+1}\in\mathbb{F}_p$ with $b_n\ne b_{n+1}$. A function $f:\mathbb{F}_p^n\to\mathbb{F}_p$ is **nested canalizing** (NCF) in the order $x_{\sigma(1)},\dots,x_{\sigma(n)}$ if

$$f(x)=b_k\quad\text{when } x_{\sigma(1)}\notin S_1,\dots,x_{\sigma(k-1)}\notin S_{k-1},\ x_{\sigma(k)}\in S_k\qquad(1\le k\le n),$$

and $f(x)=b_{n+1}$ when $x_{\sigma(j)}\notin S_j$ for all $j$. The vector $\beta=(b_1,\dots,b_{n+1})$ holds the *canalized outputs*. Let $Q_S(x)=0$ for $x\in S$ and $Q_S(x)=1$ for $x\in S^c$. For $n\ge2$ every NCF $f$ can be written as

$$f=M_1\Big(M_2\big(\cdots\big(M_{r-1}(B_{r+1}M_r+B_r)+B_{r-1}\big)\cdots\big)+B_2\Big)+B_1,$$

where $M_i=\prod_{j=1}^{k_i}Q_{S_{i_j}}(x_{i_j})$, with intervals $S_{i_j}$, are products of indicators over disjoint variable sets that partition $\{1,\dots,n\}$ ($k_i\ge1$, $k_1+\cdots+k_r=n$), $B_1\in\mathbb{F}_p$, $B_2,\dots,B_{r+1}\ne0$, and $B_{r+1}+B_r\ne0$ whenever $k_r=1$. In this form $r$ and the variable sets of $M_1,\dots,M_r$ are determined by $f$ ([Layer representation of multistate NCFs](layer-representation-of-multistate-ncfs.md)). The number $r$ is the *layer number* of $f$, the variables of $M_i$ form its $i$-th *layer*, and $k_i$ is the size of that layer. A *maximal constant block* of $(b_1,\dots,b_n)$ is a maximal run of consecutive equal entries.

**Theorem.** Let $n\ge2$ and let $f$ be an NCF with layer number $r$ and layer sizes $k_1,\dots,k_r$. Variables can be reordered only within a layer, and $r$ can be read off the canalized outputs $\beta=(b_1,\dots,b_{n+1})$ as the number of maximal constant blocks of $(b_1,\dots,b_n)$, once $\beta$ is normalized so that $b_{n+1}\ne b_{n-1}$. That is, if $f$ is nested canalizing in the orders $x_{\sigma(1)},\dots,x_{\sigma(n)}$ and $x_{\eta(1)},\dots,x_{\eta(n)}$, then for each $i$ the positions $k_1+\cdots+k_{i-1}+1,\dots,k_1+\cdots+k_i$ hold the variables of the $i$-th layer in both orders. And if $f$ is nested canalizing in some order with canalized outputs $\beta$ such that $b_{n+1}\ne b_{n-1}$, then $(b_1,\dots,b_n)$ has exactly $r$ maximal constant blocks.

If $b_{n+1}=b_{n-1}$, replacing $S_n$ by $S_n^c$ and swapping $b_n,b_{n+1}$ leaves $f$ unchanged ([Complementing the last canalizing set of an NCF](complementing-the-last-canalizing-set-of-an-ncf.md)) and gives this form. Without the normalization the count can be off by one: for $p=2$, $n=2$, $S_1=S_2=\{0\}$, $\beta=(0,1,0)$, $f=x_1(x_2+1)$ has $r=1$.

## Expansion

Set $C_i=B_1+\cdots+B_i$. Then $f$ is nested canalizing with canalized outputs $C_1$ repeated $k_1$ times, and so on up to $C_r$ repeated $k_r$ times, followed by $C_{r+1}$. Conversely, grouping consecutive equal canalized outputs of an NCF into blocks gives the layers. The condition $B_{r+1}+B_r\ne0$ when $k_r=1$ excludes $bQ_S+a$ with $a=-b$, which equals $-bQ_{S^c}$ and would collapse to $r-1$ layers.

## Sources

- Claus Kadelka, Yuan Li, Jack Kuipers, John O. Adeyeye and Reinhard Laubenbacher, "Multistate nested canalizing functions and their networks", Theoretical Computer Science 675 (2017), 1–14, <https://doi.org/10.1016/j.tcs.2017.01.031>; numbering as in arXiv:1304.3707: Corollary 3.6, with Definition 3.4 (layer number).
