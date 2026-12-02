# Market comparisons at zero transport costs

In the [many-country, many-quality quality trade model](many-country-quality-trade-model.md), under Assumption 2, consider transport costs equal to zero, so $\lambda_q = 1$ for every $q$. Then, whatever the location of production, every country faces the same effective numbers $m_q = \sum_ln^l_q$. Assume every quality is produced somewhere, so $m_q > 0$. A variety of quality $q$ sells $G^j_q(m)$ in country $j$ (from (22)), whether produced locally or abroad.

**Theorem (derived zero-cost versions).** Let $k' > k$ and $q' > q$.

1. *(Proposition 7.)* If neither $k$ nor $k'$ produces $q$ or $q'$, so that all their purchases of these qualities are imports, then the ratio of imports of $q'$ to imports of $q$ is larger in $k'$ than in $k$.
2. *(Corollary 2.)* If a country $j \notin \{k, k'\}$ produces varieties of both $q$ and $q'$, the ratio of its exports of $q'$ to its exports of $q$ is larger in market $k'$ than in market $k$.
3. *(Footnote 38.)* If $G^k_{q'}(m) \ge G^{k'}_{q'}(m)$, then $G^k_q(m) > G^{k'}_q(m)$: an exporter of $q$ sells more per variety in the poorer market $k$. Symmetrically, if $G^{k'}_q(m) \ge G^k_q(m)$, then $G^{k'}_{q'}(m) > G^k_{q'}(m)$.

**Proof.** By the [Lemma 1 page](log-supermodular-quality-demand.md) at the vector $m$, $G^{k'}_{q'}(m)/G^{k'}_q(m) > G^k_{q'}(m)/G^k_q(m)$.

(1) Country $i$'s imports of quality $\omega$ are $G^i_\omega(m)\,m_\omega$, because all $m_\omega$ varieties are foreign. The ratio for $k'$ is $\bigl(G^{k'}_{q'}m_{q'}\bigr)/\bigl(G^{k'}_qm_q\bigr)$; the factors $m_{q'}/m_q$ cancel in the comparison with $k$.

(2) $j$'s exports of $\omega$ to market $i \ne j$ are $G^i_\omega(m)\,n^j_\omega$; the factors $n^j_{q'}/n^j_q$ cancel.

(3) Rearranged, Lemma 1 reads $G^k_q/G^{k'}_q > G^k_{q'}/G^{k'}_{q'}$, and the right side is $\ge 1$ under the first hypothesis. The second statement is the same inequality read the other way: $G^{k'}_{q'}/G^k_{q'} > G^{k'}_q/G^k_q \ge 1$.

## Depends on

- [Many-country, many-quality version of the quality trade model](many-country-quality-trade-model.md)
- [Richer countries demand relatively more high quality at equal variety](log-supermodular-quality-demand.md)

## Proof depends on

- [Richer countries demand relatively more high quality at equal variety](log-supermodular-quality-demand.md)

## Sources

- P. Fajgelbaum, G. M. Grossman and E. Helpman, "Income distribution, product quality, and international trade", *Journal of Political Economy* 119(4):721–765, 2011, <https://doi.org/10.1086/662628>: Section VII.B, pp. 754–755: Proposition 7 ("Suppose that $k' > k$ and that transport costs are vanishingly small. Under assumption 2, if countries $k$ and $k'$ import goods of quality $q$ and $q'$ with $q' > q$, then $k'$ imports relatively more of quality $q'$"), Corollary 2, the Linder-type statement and fn. 38, which uses Lemma 1 and the fact that a quality produced in one market but not the other has larger local demand there. **Derived and restricted:** the page states versions at exactly zero transport costs, where all countries face the same effective variety. The source's "vanishingly small" costs (a limit) are not treated. In part 3 the hypothesis $G^k_{q'}(m) \ge G^{k'}_{q'}(m)$ is stated in place of the published production-based inequality, since at zero transport costs all markets face the same effective variety. "Imports" in part 1 is restricted to qualities neither country produces. Read in the published version.
