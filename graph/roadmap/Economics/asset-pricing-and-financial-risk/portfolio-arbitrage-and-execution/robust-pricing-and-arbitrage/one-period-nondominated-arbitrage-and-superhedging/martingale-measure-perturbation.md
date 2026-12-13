# Perturbing an approximate martingale measure into a martingale measure

In a [one-period nondominated market](one-period-nondominated-market.md), assume $\mathrm{NA}(\mathcal P)$ and let $f$ be a real random variable. There is a constant $c > 0$ such that for every probability measure $R \lll \mathcal P$ with $E_R[|\Delta S| + |f|] < \infty$ there is $Q \in \mathcal Q$ with $E_Q[|f|] < \infty$ and

$$|E_Q[f] - E_R[f]| \le c\,(1 + |E_R[f]|)\,|E_R[\Delta S]|.$$

## Depends on

- [One-period nondominated market](one-period-nondominated-market.md)

## Proof depends on

- [Fundamental lemma: expected price increments fill a neighbourhood of the origin](fundamental-lemma-relative-interior.md)

## Sources

- B. Bouchard and M. Nutz, "Arbitrage and duality in nondominated discrete-time models", *The Annals of Applied Probability* 25(2):823–859, 2015, <https://doi.org/10.1214/14-AAP1011>: Section 3.2, Lemma 3.6 ("c > 0 is a constant independent of R and Q") and its proof (PDF pp. 16–17).
