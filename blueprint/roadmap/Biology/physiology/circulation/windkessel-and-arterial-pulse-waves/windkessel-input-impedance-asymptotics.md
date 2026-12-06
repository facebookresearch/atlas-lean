# Input-impedance asymptotics of Windkessel models

Evaluating the complex harmonic input impedances of the two-, three-, and four-element Windkessel models separates their zero-frequency steady resistance and high-frequency wave-impedance limits.

**Theorem.** Let $R, C, Z_c, L > 0$ and consider complexified harmonic forcing $Q(t) = \hat{Q} e^{i\omega t}$ ($\omega \ge 0$) in the [two- and three-element Windkessel models](two-and-three-element-windkessel-models.md) and the [four-element inertial Windkessel model](four-element-windkessel-inertial-model.md). The steady harmonic input impedances $Z_k(i\omega) = \hat{P}/\hat{Q}$ ($k \in \{2, 3, 4\}$) are

$$Z_2(i\omega) = \frac{R}{1 + i\omega R C}, \qquad Z_3(i\omega) = Z_c + \frac{R}{1 + i\omega R C},$$

$$Z_4(i\omega) = \frac{i\omega L Z_c}{Z_c + i\omega L} + \frac{R}{1 + i\omega R C}.$$

**1. (Zero-frequency DC resistance.)** $Z_2(0) = R$, $Z_3(0) = R + Z_c$, and $Z_4(0) = R$.

**2. (High-frequency wave impedance.)** As $\omega \to \infty$, $Z_2(i\omega) \to 0$, whereas $Z_3(i\omega) \to Z_c$ and $Z_4(i\omega) \to Z_c$.

**Proof sketch.** Substituting harmonic phasors $P = \hat{P} e^{i\omega t}$, $P_c = \hat{P}_c e^{i\omega t}$, $Q_L = \hat{Q}_L e^{i\omega t}$, and $Q = \hat{Q} e^{i\omega t}$ into each linear state-space system solves algebraically for $\hat{P}_c = \frac{R}{1 + i\omega R C}\hat{Q}$ and $\hat{Q} - \hat{Q}_L = \frac{i\omega L}{Z_c + i\omega L}\hat{Q}$ (with nonzero denominators for real $\omega$), yielding $Z_2$, $Z_3$, and $Z_4$. Setting $\omega = 0$ gives (1). Dividing numerator and denominator of $i\omega L Z_c / (Z_c + i\omega L)$ by $i\omega$ yields $L Z_c / (L + Z_c/(i\omega)) \to Z_c$ while $R / (1 + i\omega R C) \to 0$, proving (2).

## Expansion

Derived from the displayed impedance formulas, and stated by neither cited source: for every $\omega \ge 0$ and every $k \in \{2, 3, 4\}$, $\operatorname{Re} Z_k(i\omega) > 0$ (strict passivity), since

$$\operatorname{Re}\Bigl(\frac{R}{1 + i\omega R C}\Bigr) = \frac{R}{1 + \omega^2 R^2 C^2} > 0, \qquad \operatorname{Re}\Bigl(\frac{i\omega L Z_c}{Z_c + i\omega L}\Bigr) = \frac{\omega^2 L^2 Z_c}{Z_c^2 + \omega^2 L^2} \ge 0.$$

## Depends on

- [Two- and three-element Windkessel models](two-and-three-element-windkessel-models.md)
- [Four-element inertial Windkessel model](four-element-windkessel-inertial-model.md)

## Proof depends on

- [Two- and three-element Windkessel models](two-and-three-element-windkessel-models.md)
- [Four-element inertial Windkessel model](four-element-windkessel-inertial-model.md)

## Sources

- N. Westerhof, J.-W. Lankhaar, and B. E. Westerhof, "The arterial Windkessel", *Medical & Biological Engineering & Computing* 47(2) (2009), 131–141, Section 2 (input impedances and frequency asymptotics), <https://doi.org/10.1007/s11517-008-0359-2>.
- N. Stergiopulos, B. E. Westerhof, and N. Westerhof, "Total arterial inertance as the fourth element of the Windkessel model", *American Journal of Physiology-Heart and Circulatory Physiology* 276(1) (1999), H81–H88, <https://doi.org/10.1152/ajpheart.1999.276.1.H81>.
