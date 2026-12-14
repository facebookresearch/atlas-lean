# Continuous compensator of the default indicator

Consider the [default time under partial information](default-time-under-partial-information.md), with market filtration $(\mathcal G_t)$, default time $\tau$ and probability measure $Q$. For $t\ge0$, put

$$
N_t=\mathbf1_{\{t\ge\tau\}}.
$$

**Theorem.** The process $N$ has a continuous, increasing, $(\mathcal G_t)$-predictable compensator $A$, its dual predictable projection. The process $H=N-A$ is a $(\mathcal G_t)$-martingale with a single jump at $\tau$, of size $1$.

## Depends on

- [Default time under partial information](default-time-under-partial-information.md)

## Proof depends on

- [Azéma martingale and default-time classification](azema-martingale-and-default-time-classification.md)
- The Doob–Meyer decomposition cited in Çetin, Jarrow, Protter and Yıldırım, Section 3, as Protter (1990), page 90.
- Meyer's compensation and decomposition facts, exposé I, Definition 8, Theorem 9 and n° 16.

## Expansion

- Prove the Doob–Meyer decomposition used for the single-jump process $N$.
- Establish continuity of its predictable compensator using total inaccessibility of $\tau$.
- State and prove the relevant finite-variation compensation and decomposition results of Meyer, exposé I, Theorem 9 and n° 16.

## Sources

- U. Çetin, R. Jarrow, P. Protter and Y. Yıldırım, “Modeling credit risk with partial information”, *The Annals of Applied Probability* 14(3) (2004), 1167–1178, Section 3, the paragraph defining $N$ and $A$ immediately before Theorem 3.1, DOI: 10.1214/105051604000000251.
- P.-A. Meyer, “Un cours sur les intégrales stochastiques (exposés 1 à 6)”, *Séminaire de probabilités (Strasbourg)* X (1976), 245–400, exposé I, Definition 8, Theorem 9 and n° 16.
