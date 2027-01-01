# Disjoint-pair Rademacher bound for ranking empirical risk minimization

**Lemma (Clémençon–Lugosi–Vayatis, §3, Proposition 2, first-moment case).** Let $Z_1,\ldots,Z_{2m}$ be independent copies of $Z=(X,Y)$, where $m\ge 1$, $X\in\mathcal X$, and $Y\in\{-1,1\}$. For a measurable rule $r:\mathcal X\times\mathcal X\to\{-1,1\}$ and observations $z=(x,y)$ and $z'=(x',y')$, put $\ell_r(z,z')=\mathbf 1\{(y-y')r(x,x')<0\}$ and $L(r)=\mathbb E\ell_r(Z,Z')$, where $Z'$ is an independent copy of $Z$. Let $\mathcal R$ be a nonempty countable class of such rules, and let $r_{2m}$, chosen as a measurable function of the sample, minimize the average of $\ell_r(Z_i,Z_j)$ over all ordered pairs of distinct indices, among rules in $\mathcal R$. If $\varepsilon_1,\ldots,\varepsilon_m$ are independent uniform signs independent of the sample, then

$$
\mathbb E\left[L(r_{2m})-\inf_{r\in\mathcal R}L(r)\right]
\le 4\,\mathbb E\sup_{r\in\mathcal R}\frac{1}{m}\sum_{i=1}^m\varepsilon_i\ell_r(Z_i,Z_{m+i}).
$$

The minimizer uses all pairs; the average on the right uses only disjoint pairs. The proof of Proposition 2 combines the empirical minimizer comparison in (3.1), the pairing reduction in Lemma A.1, and Rademacher symmetrization.

## Depends on

## Sources

- S. Clémençon, G. Lugosi and N. Vayatis, *Ranking and empirical minimization of U-statistics*, Annals of Statistics 36(2) (2008), §3, equation (3.1) and Proposition 2 with its proof, p. 849. <https://doi.org/10.1214/009052607000000910>
