# Linear sinusoidally modulated reduction of the heart-period model

In the [minimal model of heart period and vagal tone](minimal-model-of-heart-period-and-vagal-tone.md) with the
linearized baroreflex and without respiratory gating, the source replaces the respiratory inputs by a sinusoidal
modulation of the vagal signal. With $x = T_L$ and $y = C_{VN}$ this gives the linear system

$$\frac{dx}{dt} = -S_1 (x - x_0) + b_1 y, \qquad \frac{dy}{dt} = -S_2 (y - y_0) - b_2 x - d \sin(\omega t),$$

where $x_0 = T_{L0} - S_M/S_1$, $b_1 = c_0$, $y_0 = C_{VN0} + c_2 k_2/S_2 - c_3 \gamma\delta/(4 S_2)$ and
$b_2 = -c_3\gamma\delta^2/(4 V_c R_s)$, with the constants of the minimal model, $S_1 \ne 0$, $S_2 \ne 0$ and
$V_c, R_s, \delta > 0$ (page restriction, needed for these expressions to be defined), a real amplitude $d$ and a modulation
frequency $\omega > 0$.

## Remarks

Background from the source, not part of the definition.

The source notes that $\gamma < 0$ and $b_2 > 0$ for its parameters. The sinusoidal term stands for
the simplest form of respiratory modulation of the vagal signal, central and peripheral together.

The source's closed-form amplitude of the long-term heart-period oscillation of this system (its Equations (8)–(9)) is
not stated here.

## Depends on

- [Minimal model of heart period and vagal tone](minimal-model-of-heart-period-and-vagal-tone.md), for the model being
  reduced and its constants

## Proof depends on

## Sources

- A. Ben-Tal, S. S. Shamailov and J. F. Paton, "Central regulation of heart rate and the appearance of respiratory sinus arrhythmia: New insights from mathematical modeling", *Mathematical Biosciences* 255 (2014), 71–82, <https://doi.org/10.1016/j.mbs.2014.06.015>; accepted author manuscript in PubMed Central (<https://pmc.ncbi.nlm.nih.gov/articles/PMC4146737/>); section and equation numbers are those of that manuscript: Section 4.1.4, Equations (6)–(7) (the simplified linear system, the definitions of $x$, $y$, $x_0$, $b_1$, $y_0$ and $b_2$, "Note that $\gamma < 0$ and $b_2 > 0$", and the description of the sinusoidal term).
