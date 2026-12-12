# Otis-Fenn-Rahn optimal breathing frequency theorem

For a single-compartment lung breathing sinusoidally at fixed alveolar ventilation, the mechanical work rate has a unique minimum over breathing frequency, given by Otis's closed-form formula, close to spontaneous resting rates.

Let a lung with elastance $K'>0$, airway resistance $K''>0$ and dead space $V_D>0$ maintain alveolar ventilation $V_A>0$ by sinusoidal breathing at frequency $f>0$ with tidal volume $V_T=V_A/f+V_D$, and let the inspiratory work rate be

$$
W(f)=\frac{K'}{2}fV_T^2+\frac{\pi^2K''}{4}f^2V_T^2 .
$$

**Theorem (Otis, Fenn and Rahn, 1950).** Under the hypotheses above $W$ has a unique minimizer on $(0,\infty)$,

$$
f^*=\frac{-K'V_D+\sqrt{K'^2V_D^2+4\pi^2K'K''V_AV_D}}{2\pi^2K''V_D},
$$

with $W$ strictly decreasing on $(0,f^*)$ and strictly increasing on $(f^*,\infty)$.

## Depends on

None.

## Proof depends on

- [Alveolar carbon dioxide is inversely proportional to alveolar ventilation](../../respiration/alveolar-ventilation-equation.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Elastic and resistive work of breathing for sinusoidal flow in a single-compartment lung
2. Constraint linking frequency, tidal volume, dead space and alveolar ventilation
3. Minimization of the work rate over frequency and the closed-form optimal frequency

## Sources

- [A. B. Otis, W. O. Fenn and H. Rahn, *Mechanics of breathing in man*, J. Appl. Physiol. 2 (1950), 592-607](https://doi.org/10.1152/jappl.1950.2.11.592)
