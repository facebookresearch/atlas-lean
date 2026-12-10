# Equilibrium without money

Consider the [payments economy with bankers and money](payments-economy-with-bankers-and-money.md) with no money, $M_t = 0$ for all $t$, and $\alpha\theta > 0$. Let $\varphi^n_t$ be the
relative price of good 1 in terms of the bond in the first subperiod of period $t$, and let

$$\varphi^n = \kappa + \frac{1 - \alpha\theta}{\alpha\theta}(\kappa - \underline\kappa) .$$

**Proposition 2.** Assume $\varphi^n < u'(0)$. Then in every [equilibrium](equilibrium-of-the-payments-economy.md) of the nonmonetary economy, $\varphi^n_t = \varphi^n$ for all $t$, consumption of
good 1 is $\bar y^n_C$ with $u'(\bar y^n_C) = \varphi^n$, and production of good 1 is $y^n_P = \bar y^n_C/\alpha$. An equilibrium exists.

*Proof.* We use the source's Lemma 1, proved in its supplementary material, which gives the first-subperiod outcomes for a given price $\varphi^n_t$.

- *Lemma 1 in brief.* The second-subperiod value is linear, $W^i_t(a^g) = a^g + \bar W^i_t$. Hence a consumer buys $\bar y_{Ct} = D(\varphi^n_t)$, paying with bonds; a producer
    without a banker keeps his inventory; a producer with a banker sells all of it when $\varphi^n_t > \underline\kappa$; and a producer's expected revenue per unit of
    good 1 is

    $$R^n(\varphi^n_t) = \underline\kappa + \alpha\theta(\varphi^n_t - \underline\kappa)\zeta(\varphi^n_t - \underline\kappa),$$

    with $\zeta(z) = 1$ for $z > 0$, $\zeta(z) = 0$ for $z < 0$ and $\zeta(0) \in [0, 1]$, so that his production solves $\max_{y\ge0}[R^n(\varphi^n_t) - \kappa]y$.

- *Necessity of the price.* Production is finite, so $R^n(\varphi^n_t) \le \kappa$. Since $\underline\kappa < \kappa$, this holds if and only if $\varphi^n_t \le \varphi^n$.
- *The price.* If $\varphi^n_t < \varphi^n$, then $R^n(\varphi^n_t) < \kappa$ and producers produce nothing, while consumers demand $D(\varphi^n_t) > 0$, because $\varphi^n_t < \varphi^n < u'(0)$. The
    market for good 1 cannot clear, so $\varphi^n_t = \varphi^n$.

- *Allocation.* At $\varphi^n_t = \varphi^n > \underline\kappa$, consumers buy $D(\varphi^n)$, producers are indifferent over output, and the fraction $\alpha$ who meet a banker sell all their output.
    Market clearing gives $D(\varphi^n) = \alpha y^n_P$.

- *Existence.* With $\varphi^n_t = \varphi^n$, production $y^n_P = D(\varphi^n)/\alpha$ and the remaining choices from Lemma 1, all conditions of Definition 1 hold. $\square$

The source states that the equilibrium is unique; as its supplement explains, the price path and the allocation of good 1 are unique, and the
rest of the equilibrium is given by Lemma 1. This page states uniqueness in that sense. The condition $\alpha\theta > 0$ makes $\varphi^n$ finite.

## Depends on

- [Payments economy with bankers and money](payments-economy-with-bankers-and-money.md)
- [Equilibrium of the payments economy](equilibrium-of-the-payments-economy.md)

## Proof depends on

None.

## Sources

- R. Lagos and S. Zhang, "The limits of onetary economics: on money as a constraint on market power", *Econometrica* 90(3):1177–1204, 2022, <https://doi.org/10.3982/ECTA17319>, Section 4, Proposition 2 and equations (12)–(13) (p.1186), and the supplementary material, Appendix B, Lemma 1 and the proofs of Lemma 1 and Proposition 2 (supplement pp.2–4).
