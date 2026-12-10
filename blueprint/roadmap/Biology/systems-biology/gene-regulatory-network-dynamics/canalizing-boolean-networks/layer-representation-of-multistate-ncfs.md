# Layer representation of multistate NCFs

This page asks which multistate functions over a prime field $\mathbb{F}_p$, with interval canalizing input sets, are nested canalizing. It also asks how such functions can be written as polynomials built from nested products of indicator functions.

**Setting.** Let $\mathbb{F}_p=\{0,1,\dots,p-1\}$ with its natural order, $p$ prime, with addition and multiplication modulo $p$. A proper subset $S\subsetneq\mathbb{F}_p$ is an *interval* if $S=\{0,\dots,j\}$ or $S^c=\{0,\dots,j\}$ for some $0\le j<p-1$, so there are $2(p-1)$ intervals. Fix a permutation $\sigma$ of $\{1,\dots,n\}$, intervals $S_1,\dots,S_n$, and outputs $b_1,\dots,b_{n+1}\in\mathbb{F}_p$ with $b_n\ne b_{n+1}$. A function $f:\mathbb{F}_p^n\to\mathbb{F}_p$ is **nested canalizing** (NCF) in the order $x_{\sigma(1)},\dots,x_{\sigma(n)}$ if

$$f(x)=b_k\quad\text{when } x_{\sigma(1)}\notin S_1,\dots,x_{\sigma(k-1)}\notin S_{k-1},\ x_{\sigma(k)}\in S_k\qquad(1\le k\le n),$$

and $f(x)=b_{n+1}$ when $x_{\sigma(j)}\notin S_j$ for all $j$. The function $f$ is nested canalizing if it is so in some order, with some intervals and outputs. Such functions are the multistate analogue of the nested canalizing Boolean rules found in published gene regulatory network models. Let $Q_S(x)=0$ for $x\in S$ and $Q_S(x)=1$ for $x\in S^c$.

**Theorem.** For $n\ge2$, $f$ is nested canalizing iff it can be written as

$$f=M_1\Big(M_2\big(\cdots\big(M_{r-1}(B_{r+1}M_r+B_r)+B_{r-1}\big)\cdots\big)+B_2\Big)+B_1,$$

where $M_i=\prod_{j=1}^{k_i}Q_{S_{i_j}}(x_{i_j})$, with intervals $S_{i_j}$, are products of indicators over disjoint variable sets that partition $\{1,\dots,n\}$ ($k_i\ge1$, $k_1+\cdots+k_r=n$), $B_1\in\mathbb{F}_p$, $B_2,\dots,B_{r+1}\ne0$, and $B_{r+1}+B_r\ne0$ whenever $k_r=1$. This form is unique up to the order of the factors in each $M_i$ and, when $k_r=1$ and $M_r=Q_S(x_m)$, up to replacing $S,B_{r+1},B_r$ by $S^c,-B_{r+1},B_r+B_{r+1}$. In particular the layer number $r$ and the variable sets of $M_1,\dots,M_r$ are determined by $f$.

## Expansion

Set $b_i=B_1+\cdots+B_i$. Expanding the nested form shows that the variables of $M_1$ canalize to $B_1$. When all of them are non-canalizing, the variables of $M_2$ canalize to $B_1+B_2\ne B_1$, and so on. Conversely, grouping consecutive equal canalized outputs of an NCF into blocks gives the layers. The layers are unique because a variable canalizes $f$ only if it lies in the first layer: deeper variables canalize only subfunctions, and those have different outputs. The condition $B_{r+1}+B_r\ne0$ when $k_r=1$ excludes $bQ_S+a$ with $a=-b$, which equals $-bQ_{S^c}$ and would collapse to $r-1$ layers. The source states the form as unique without exception. But when $k_r=1$, $B_{r+1}Q_S+B_r=-B_{r+1}Q_{S^c}+(B_r+B_{r+1})$, and both sides meet all the conditions. For example, over $\mathbb{F}_3$, $Q_{\{0\}}(x_1)(Q_{\{0\}}(x_2)+1)=Q_{\{0\}}(x_1)(2Q_{\{1,2\}}(x_2)+2)$.

## Sources

- Claus Kadelka, Yuan Li, Jack Kuipers, John O. Adeyeye and Reinhard Laubenbacher, "Multistate nested canalizing functions and their networks", Theoretical Computer Science 675 (2017), 1–14, <https://doi.org/10.1016/j.tcs.2017.01.031>; numbering as in arXiv:1304.3707: Theorem 3.1.
