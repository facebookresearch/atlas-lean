# Hoeffding decomposition of empirical excess ranking risk

**Lemma (Clémençon–Lugosi–Vayatis, §4, excess-risk decomposition).** Let $Z_1,\ldots,Z_n$ be independent copies of $Z=(X,Y)$, with $n\ge 2$, $X\in\mathcal X$, and $Y\in\{-1,1\}$. For a measurable rule $r:\mathcal X\times\mathcal X\to\{-1,1\}$ write $\ell_r((x,y),(x',y'))=\mathbf 1\{(y-y')r(x,x')<0\}$. Fix a Bayes rule $r^*$, meaning a rule minimizing $\mathbb E\ell_r(Z,Z')$ over all measurable rules, where $Z'$ is independent of $Z$ and has the same law. Suppose the excess-loss kernel $q_r=\ell_r-\ell_{r^*}$ is symmetric. Set $\Delta(r)=\mathbb E q_r(Z,Z')$ and

$$
h_r(z)=\mathbb E q_r(z,Z')-\Delta(r),\qquad
g_r(z,z')=q_r(z,z')-\Delta(r)-h_r(z)-h_r(z').
$$

Writing $\Delta_n(r)=\frac{1}{n(n-1)}\sum_{i\ne j}q_r(Z_i,Z_j)$ for the empirical excess risk, one has

$$
\Delta_n(r)-\Delta(r)=\frac{2}{n}\sum_{i=1}^n h_r(Z_i)+\frac{1}{n(n-1)}\sum_{i\ne j}g_r(Z_i,Z_j).
$$

The second term is degenerate: $\mathbb E[g_r(Z,Z')\mid Z]=0$.

## Depends on

## Sources

- S. Clémençon, G. Lugosi and N. Vayatis, *Ranking and empirical minimization of U-statistics*, Annals of Statistics 36(2) (2008), §4, definition of the excess-loss kernel and the decomposition immediately preceding Assumption 4, pp. 851–852. <https://doi.org/10.1214/009052607000000910>
