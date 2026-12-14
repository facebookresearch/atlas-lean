# Predictable representation by Azéma's martingale

In the setting of [Azéma's martingale of Brownian signs](azema-martingale-of-brownian-signs.md), fix $T>0$ and let $Z$ be a square-integrable $(\mathcal G_t)_{0\le t\le T}$-martingale.

**Theorem.** There exists a $(\mathcal G_t)$-predictable process $h$ such that

$$
Z_t=Z_0+\int_0^t h_s\,dM_s,
\qquad 0\le t\le T.
$$

## Depends on

- [Azéma martingale of Brownian signs](azema-martingale-of-brownian-signs.md)

## Proof depends on

- Émery's predictable representation result for the Brownian-sign martingale, cited in Çetin, Jarrow, Protter and Yıldırım, Section 3, equation (3.3).
- Émery, Proposition 3(i): the representation/extremality characterization for a solution of a structure equation.

## Expansion

- Verify the hypotheses of Émery, Proposition 3(i), and establish the required extremality for the Brownian-sign martingale.
- Give the intervening results applying that characterization to obtain predictable representation for $M$.

## Sources

- U. Çetin, R. Jarrow, P. Protter and Y. Yıldırım, “Modeling credit risk with partial information”, *The Annals of Applied Probability* 14(3) (2004), 1167–1178, Section 3, proof of Theorem 3.1, equation (3.3), DOI: 10.1214/105051604000000251.
- M. Émery, “On the Azéma martingales”, *Séminaire de probabilités (Strasbourg)* XXIII (1989), 66–87, Proposition 3(i).
