# Exterior circle estimate for a torus integral

Let $d\ge 2$ and $p=(p',p_d)\in(\mathbb C^*)^d$. Write $|v|_1=\sum_{j=1}^d|v_j|$ for $v\in\mathbb R^d$ or $v\in\mathbb N^d$, and $T(p')$ for the torus $\{z'\in(\mathbb C^*)^{d-1}:|z'_j|=|p_j|\text{ for }j=1,\dots,d-1\}$, oriented by increasing torus angles. Let $E\subseteq T(p')$ be [compact](../../../../../Topology/compactness/compact-subsets/compact-subset.md) and let $C$ be a positively oriented circle about $0$ of radius $R>|p_d|$. Let $F$ be holomorphic on an open set containing $E\times C$. For $r=(r',r_d)\in\mathbb N^d$, with $\mathbb N=\{0,1,2,\dots\}$, put $p^r=\prod_{j=1}^d p_j^{r_j}$ and $(z')^{-r'-\mathbf 1}=\prod_{j=1}^{d-1}(z'_j)^{-r_j-1}$, and define

$$I_r=\frac{1}{(2\pi i)^d}\int_E (z')^{-r'-\mathbf 1}\left(\int_C F(z',w)w^{-r_d-1}\,dw\right)dz'.$$

Let $\rho\in\mathbb R^d$ satisfy $|\rho|_1=1$ and $\rho_d>0$. Then there is a constant $C_0>0$, independent of $r$, such that $|p^r I_r|\le C_0(|p_d|/R)^{r_d}$ for every $r\in\mathbb N^d$. Moreover, there are a neighbourhood $U$ of $\rho$ in the unit direction set $\{\sigma\in\mathbb R^d:|\sigma|_1=1\}$ and constants $c,C>0$, independent of $r$, such that $|p^r I_r|\le Ce^{-c|r|_1}$ for every nonzero $r\in\mathbb N^d$ with $r/|r|_1\in U$.

## Depends on

- [Compact subset](../../../../../Topology/compactness/compact-subsets/compact-subset.md)

## Proof depends on

None.

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition, Cambridge University Press, 2024, proof of Lemma 10.57, printed pp. 345–346. [Public author PDF](https://acsvproject.com/PemantleWilsonMelczer23.pdf#page=346).
