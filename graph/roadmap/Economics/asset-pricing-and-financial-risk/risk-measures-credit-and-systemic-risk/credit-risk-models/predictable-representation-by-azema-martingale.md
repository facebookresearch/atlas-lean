# Predictable representation by Azéma's martingale

In the setting of [Azéma's martingale of Brownian signs](azema-martingale-of-brownian-signs.md), fix $T>0$ and let $Z$ be a square-integrable $(\mathcal G_t)_{0\le t\le T}$-[martingale](../../../../Probability/martingales/martingales-submartingales-and-supermartingales/martingale.md).

There exists a $(\mathcal G_t)$-predictable process $h$ such that
$$
Z_t=Z_0+\int_0^t h_s\,dM_s,
\qquad 0\le t\le T.
$$

## Depends on

- [Azéma martingale of Brownian signs](azema-martingale-of-brownian-signs.md)
- [Martingales, submartingales and supermartingales](../../../../Probability/martingales/martingales-submartingales-and-supermartingales/martingale.md)

## Proof depends on

None.

## Expansion

- Define a $(\mathcal G_t)$-predictable process (used without definition in Çetin, Jarrow, Protter and Yıldırım, Section 3).
- Define the stochastic integral $\int_0^t h_s\,dM_s$ of a predictable process against a square-integrable martingale (used without definition in Çetin, Jarrow, Protter and Yıldırım, Section 3).
- Prove that the law of $M$ is an extreme point of the set of probabilities under which $M$ is a martingale satisfying $d[M,M]_t=dt-M_{t-}\,dM_t$ (Émery, Proposition 3(i)).

## Sources

- U. Çetin, R. Jarrow, P. Protter and Y. Yıldırım, “Modeling credit risk with partial information”, *The Annals of Applied Probability* 14(3) (2004), 1167–1178, Section 3, proof of Theorem 3.1, equation (3.3), DOI: 10.1214/105051604000000251.
- M. Émery, “On the Azéma martingales”, *Séminaire de probabilités (Strasbourg)* XXIII (1989), 66–87, Proposition 3(i).
