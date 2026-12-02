# No-entry inequalities and demand ratios at fixed transport costs

Work in the [many-country, many-quality quality trade model](many-country-quality-trade-model.md), allowing populations $N^k > 0$ in (22) (multiply $G^k_q$ by $N^k$; with $K = 2$ and two qualities this is the two-country setting). Fix transport costs with every $\lambda_q \in (0, 1)$. *(Definition used here, following the no-profit conditions of the source's Appendix E.3.)* A *trade equilibrium* is a family $(n^k_q)$ of nonnegative numbers such that every quality is produced in some country (so all effective numbers (21) are positive) and, with $d^j_q = G^j_q(\tilde n^j)$ and $S^k_q = d^k_q + \lambda_q\sum_{l \ne k}d^l_q$ the sales of one variety of $q$ located in $k$:

- every producing cell breaks even: $S^k_q = x_q$ whenever $n^k_q > 0$;
- no entry is profitable: $S^k_q \le x_q$ whenever $n^k_q = 0$.

**Theorem.** In every trade equilibrium:

1. If country $k$ produces $q$, then $d^{k'}_q \le d^k_q$ for every country $k'$, with equality if $k'$ also produces $q$.
2. If $k$ produces $q$ and $k'$ produces $q'$, then

    $$\frac{G^{k'}_{q'}(\tilde n^{k'})}{G^k_{q'}(\tilde n^k)} \ge 1 \ge \frac{G^{k'}_q(\tilde n^{k'})}{G^k_q(\tilde n^k)}.$$

3. If $k$ and $k'$ both produce $q$ and $q'$, then $G^{k'}_q(\tilde n^{k'})/G^k_q(\tilde n^k) = 1$ ${}= G^{k'}_{q'}(\tilde n^{k'})/G^k_{q'}(\tilde n^k)$.

**Proof.** (1) $S^{k'}_q - S^k_q = (1 - \lambda_q)(d^{k'}_q - d^k_q)$, because the export terms differ only in the countries $k$ and $k'$. Since $S^k_q = x_q \ge S^{k'}_q$ and $\lambda_q < 1$, $d^{k'}_q \le d^k_q$; if $k'$ also produces $q$ then $S^{k'}_q = x_q$ too, and equality holds. (2) By (1), $d^{k'}_q \le d^k_q$ and $d^k_{q'} \le d^{k'}_{q'}$; all these demands are positive. (3) By the equality case of (1) for $q$ and for $q'$.

## Depends on

- [Many-country, many-quality version of the quality trade model](many-country-quality-trade-model.md)

## Proof depends on

No page: the proof subtracts the break-even and no-entry conditions, as shown above.

## Sources

- P. Fajgelbaum, G. M. Grossman and E. Helpman, "Income distribution, product quality, and international trade", *Journal of Political Economy* 119(4):721–765, 2011, <https://doi.org/10.1086/662628>: Appendix E.3, pp. 762–763 (the four break-even and no-profit conditions for producers of $q$ in $k$ and $q'$ in $k'$, which "imply $d^k_q \ge d^{k'}_q$, $d^{k'}_{q'} \ge d^k_{q'}$, and therefore $d^{k'}_{q'}/d^k_{q'} \ge d^{k'}_q/d^k_q$"), fn. 34 and fn. 36 (both producers of a quality make the same domestic sales), and fn. 37, p. 754 (two countries producing $q$ and $q'$ have $d^k_q = d^{k'}_q$ and $d^k_{q'} = d^{k'}_{q'}$). These are the source's fixed-cost steps. The equilibrium definition is this page's, taken from the source's no-profit conditions. Read in the published version.
