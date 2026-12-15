# Continuous compensator of the default indicator

Consider the [default time under partial information](default-time-under-partial-information.md), with market [filtration](../../../../Probability/martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md) $(\mathcal G_t)$, default time $\tau$ and [probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md) $Q$. For $t\ge0$, put
$$
N_t=\mathbf1_{\{t\ge\tau\}}.
$$

The process $N$ has a continuous, increasing, $(\mathcal G_t)$-predictable compensator $A$. The process $H=N-A$ is a $(\mathcal G_t)$-[martingale](../../../../Probability/martingales/martingales-submartingales-and-supermartingales/martingale.md).

## Depends on

- [Default time under partial information](default-time-under-partial-information.md)
- [Filtrations and stopping times](../../../../Probability/martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Martingales, submartingales and supermartingales](../../../../Probability/martingales/martingales-submartingales-and-supermartingales/martingale.md)
- [Totally inaccessible stopping time](totally-inaccessible-stopping-time.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)

## Proof depends on

- [Classification of the default and distress times](azema-martingale-and-default-time-classification.md)

## Expansion

- Define a $(\mathcal G_t)$-predictable process (used without definition in Çetin, Jarrow, Protter and Yıldırım, Section 3).
- Define the compensator of an adapted, increasing, integrable process (Meyer, exposé I, Définition 8).
- Prove that every adapted, increasing, integrable, right-continuous process has a predictable compensator (used without proof in Çetin, Jarrow, Protter and Yıldırım, Section 3; Meyer, exposé I, n° 16).
- Prove that, for every [totally inaccessible](totally-inaccessible-stopping-time.md) stopping time $R$, the compensator of $(\mathbf 1_{\{t\ge R\}})_{t\ge0}$ is continuous (used without proof in Çetin, Jarrow, Protter and Yıldırım, Section 3).

## Sources

- U. Çetin, R. Jarrow, P. Protter and Y. Yıldırım, “Modeling credit risk with partial information”, *The Annals of Applied Probability* 14(3) (2004), 1167–1178, Section 3, the paragraph defining $N$ and $A$ immediately before Theorem 3.1, DOI: 10.1214/105051604000000251.
- P.-A. Meyer, “Un cours sur les intégrales stochastiques (exposés 1 à 6)”, *Séminaire de probabilités (Strasbourg)* X (1976), 245–400, exposé I, Définition 8 and n° 16.
