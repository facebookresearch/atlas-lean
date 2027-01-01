# A projected-variance VC tail bound for ranking empirical risk minimization

**Theorem (Clémençon–Lugosi–Vayatis, §4, Corollary 6).** Let $Z=(X,Y)$ and $Z'=(X',Y')$ be independent observations with the same law on $\mathcal X\times\{-1,1\}$. For a measurable rule $r:\mathcal X\times\mathcal X\to\{-1,1\}$ and observations $z=(x,y)$ and $z'=(x',y')$, write $\ell_r(z,z')=\mathbf 1\{(y-y')r(x,x')<0\}$ and $L(r)=\mathbb E\ell_r(Z,Z')$. Fix a Bayes rule $r^*$, meaning a measurable rule minimizing $L(r)$ over all measurable rules, and set $L^*=L(r^*)$. Let $\mathcal R$ be a nonempty countable class of rules whose sets $\{(x,x'):r(x,x')=1\}$ have finite VC dimension $V$. Suppose the kernels $q_r=\ell_r-\ell_{r^*}$ are symmetric for $r\in\mathcal R$. Set $h_r(z)=\mathbb E q_r(z,Z')-(L(r)-L^*)$. Assume that for constants $c>0$ and $\alpha\in[0,1]$,

$$
\operatorname{Var}(h_r(Z))\le c(L(r)-L^*)^\alpha\qquad(r\in\mathcal R),
$$

where the right-hand side is interpreted as $c$ when $\alpha=0$. From $n\ge 2$ independent observations $Z_1,\ldots,Z_n$ with the law of $Z$, let $r_n$, chosen as a measurable function of the sample, minimize the average of $\ell_r(Z_i,Z_j)$ over all ordered pairs of distinct indices, among rules in $\mathcal R$. Then there is a constant $K$ depending only on $c$ and $\alpha$, independent of $n$, $\delta$, $V$, $\mathcal R$, and the law of $Z$, such that for each $0<\delta<1$, with probability at least $1-\delta$,

$$
L(r_n)-L^*
\le 2\left(\inf_{r\in\mathcal R}L(r)-L^*\right)+K\left(\frac{V\log(n/\delta)}{n}\right)^{1/(2-\alpha)}.
$$

## Depends on

## Proof depends on

- [Hoeffding decomposition of empirical excess ranking risk](hoeffding-decomposition-of-empirical-excess-ranking-risk.md)

## Sources

- S. Clémençon, G. Lugosi and N. Vayatis, *Ranking and empirical minimization of U-statistics*, Annals of Statistics 36(2) (2008), §4, Assumption 4, p. 852, and Corollary 6 with its proof, pp. 855–856. <https://doi.org/10.1214/009052607000000910>
