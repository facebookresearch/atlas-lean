# Common sales and the direction of net exports with many countries

In a diversified trade equilibrium of the [many-country, many-quality quality trade model](many-country-quality-trade-model.md):

**Theorem.**

1. For every quality $q$ and every country $k$, $d^k_q = x_q/(1 + \lambda_q(K - 1))$; in particular the domestic sales of a variety of quality $q$ are the same in every country.
2. For countries $k \ne k'$ and every $q$, $n^{k'}_q - n^k_q = (\tilde n^{k'}_q - \tilde n^k_q)/(1 - \lambda_q)$, and $k'$'s net exports to $k$ of quality $q$ equal $\lambda_qd_q(n^{k'}_q - n^k_q)$ with $d_q = x_q/(1 + \lambda_q(K - 1))$. So $k'$ is a net exporter of $q$ to $k$ exactly when $\tilde n^{k'}_q > \tilde n^k_q$, and a net importer exactly when $\tilde n^{k'}_q < \tilde n^k_q$.

**Proof.** (1) Put $D_q = \sum_ld^l_q$. The break-even condition reads $d^k_q + \lambda_q(D_q - d^k_q) = x_q$, that is $(1 - \lambda_q)d^k_q = x_q - \lambda_qD_q$, the same for every $k$; since $\lambda_q < 1$, all $d^k_q$ are equal, to $d_q$ say. Then $d_q + \lambda_q(K - 1)d_q = x_q$.

(2) With $S_q = \sum_ln^l_q$, (21) gives $\tilde n^k_q = (1 - \lambda_q)n^k_q + \lambda_qS_q$, so $\tilde n^{k'}_q - \tilde n^k_q = (1 - \lambda_q)(n^{k'}_q - n^k_q)$. Net exports are

$$\lambda_qd^k_qn^{k'}_q - \lambda_qd^{k'}_qn^k_q = \lambda_qd_q(n^{k'}_q - n^k_q)$$

by (1), with $\lambda_qd_q > 0$.

## Depends on

- [Many-country, many-quality version of the quality trade model](many-country-quality-trade-model.md)

## Proof depends on

No page: the proof solves the linear break-even conditions, as shown above.

## Sources

- P. Fajgelbaum, G. M. Grossman and E. Helpman, "Income distribution, product quality, and international trade", *Journal of Political Economy* 119(4):721–765, 2011, <https://doi.org/10.1086/662628>: Section VII.A, p. 752, fn. 34 ("This implies $d^k_q = x_q/(1 + \lambda_q(K - 1))$ for all $q \in Q$ and all $k$"; a producer in $k$ "exports $\lambda_qd^l_q = \lambda_qd^k_q$ units of this good to every foreign market"), fn. 35 ("$n^{k'}_q - n^k_q$ ${}= \frac{1}{1 - \lambda_q}(\tilde n^{k'}_q - \tilde n^k_q)$"), and the text ("the latter will be a net exporter of varieties of quality $q$ if and only if there are more varieties with this quality produced in $k'$ than in $k$"). Read in the published version (extracted text).
