# Classification of the default and distress times

Consider the [default time under partial information](default-time-under-partial-information.md), with reflected process $Y$, distress parameter $\alpha$, distress time $\tau_\alpha$, default time $\tau$, market [filtration](../../../../Probability/martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md) $(\mathcal G_t)$ and [probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md) $Q$. Set
$$
M_t=E_Q[(2/\sqrt{\pi})Y_t\mid\mathcal G_t],
\qquad t\ge0,
$$
where $E_Q[\,\cdot\mid\mathcal G_t]$ denotes [conditional expectation](../../../../Probability/foundations/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md) under $Q$ given $\mathcal G_t$, and write $\Delta M_t=M_t-M_{t-}$ for its jumps.

The default time $\tau$ is [totally inaccessible](totally-inaccessible-stopping-time.md) in $(\mathcal G_t)$, the distress time $\tau_\alpha$ is a predictable $(\mathcal G_t)$-stopping time, that is, there are $(\mathcal G_t)$-stopping times $T_n$ with $T_n<\tau_\alpha$ on $\{\tau_\alpha>0\}$ and $T_n\uparrow\tau_\alpha$, and
$$
Q(\tau_\alpha<\tau)=1.
$$

## Depends on

- [Default time under partial information](default-time-under-partial-information.md)
- [Totally inaccessible stopping time](totally-inaccessible-stopping-time.md)
- [Conditional expectation given a σ-field](../../../../Probability/foundations/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)
- [Multidimensional Brownian motion](../../../../Probability/stochastic-calculus/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)
- [Filtrations and stopping times](../../../../Probability/martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)

## Proof depends on

- [Azéma martingale of Brownian signs](azema-martingale-of-brownian-signs.md)

## Expansion

- Prove that $Y$ is a [Brownian motion](../../../../Probability/stochastic-calculus/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md) under $Q$ (stated without proof in Çetin, Jarrow, Protter and Yıldırım, 2004, arXiv:math/0407060v1, Section 3).
- Prove that $\tau=\inf\{t>0:\Delta M_t\ge\alpha\}$ (stated without proof in Çetin, Jarrow, Protter and Yıldırım, 2004, arXiv:math/0407060v1, Section 3, after equation (3.2)).
- Prove that every jump time of $M$ is totally inaccessible in $(\mathcal G_t)$ (used without proof in Çetin, Jarrow, Protter and Yıldırım, 2004, arXiv:math/0407060v1, Section 3, after equation (3.2)).
- Prove that $\tau_\alpha=\inf\{t>0:M_{t-}\le-\alpha\}$ (stated without proof in Çetin, Jarrow, Protter and Yıldırım, 2004, arXiv:math/0407060v1, Section 3, after equation (3.2)).
- Prove that $\Delta M_t=-M_{t-}\mathbf 1_{\{M_{t-}\ne M_t\}}$ for every $t>0$ (stated without proof in Çetin, Jarrow, Protter and Yıldırım, 2004, arXiv:math/0407060v1, Section 3, after equation (3.2)).
- Prove that $\tau_\alpha$ is a predictable $(\mathcal G_t)$-stopping time (stated without proof in Çetin, Jarrow, Protter and Yıldırım, 2004, arXiv:math/0407060v1, Section 3, after equation (3.2)).

## Sources

- U. Çetin, R. Jarrow, P. Protter and Y. Yıldırım, “Modeling credit risk with partial information”, *The Annals of Applied Probability* 14(3) (2004), 1167–1178, Section 3, the paragraph after equation (3.2) and before Theorem 3.1, DOI: 10.1214/105051604000000251.
- P.-A. Meyer, “Un cours sur les intégrales stochastiques (exposés 1 à 6)”, *Séminaire de probabilités (Strasbourg)* X (1976), 245–400, exposé I, N6.
- arXiv:math/0407060v1 (2004), read; published as U. Çetin, R. Jarrow, P. Protter and Y. Yıldırım, Ann. Appl. Probab. 14 (2004), 1167–1178.
