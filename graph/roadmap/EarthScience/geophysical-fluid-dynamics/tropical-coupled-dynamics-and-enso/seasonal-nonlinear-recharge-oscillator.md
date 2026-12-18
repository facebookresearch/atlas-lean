# Seasonal nonlinear recharge oscillator for ENSO

Vialard and coauthors extend the [linear recharge oscillator](jin-recharge-oscillator-enso-model.md) by letting the Bjerknes feedback vary over the year and by changing the temperature tendency for warm and cold anomalies.

Use the regions in Table 2 of the review. Both averages cover latitudes $5^\circ\mathrm S$ to $5^\circ\mathrm N$. The real variable $T$ is the sea surface temperature anomaly averaged over Niño-3, from $150^\circ\mathrm W$ to $90^\circ\mathrm W$. For $h\in\mathbb R$ use the anomaly in the depth of the $20^\circ\mathrm C$ isotherm averaged across the Pacific from $120^\circ\mathrm E$ to $80^\circ\mathrm W$.

Let $t$ be time in years. Write $R_0\in\mathbb R$ for the mean feedback, $R_a>0$ for its seasonal amplitude, $\omega_a=2\pi$ for the annual angular frequency and $\phi\in\mathbb R$ for the phase. The delayed feedback, discharge and adjustment coefficients are $F_1,F_2,\varepsilon>0$, respectively.

For given values $\xi_T,\xi_h\in\mathbb R$ of the two unit-amplitude red noise inputs, with forcing amplitudes $\sigma_T,\sigma_h>0$, the **seasonal nonlinear recharge oscillator** assigns the instantaneous tendencies

$$
\begin{aligned}
R(t)&=R_0-R_a\sin(\omega_a t-\phi),\\
\dot T&=R(t)T+F_1h+\sigma_T\xi_T\bigl(1+B\max(T,0)\bigr)+bT^2+cT^3,\\
\dot h&=-\varepsilon h-F_2T+\sigma_h\xi_h.
\end{aligned}
$$

Here $B\ge 0$ controls the extra wind forcing on the warm side, $b\ge 0$ the quadratic warming term and $c\le 0$ the cubic saturation term. At least one of $B,b,c$ is nonzero. Red noise here means forcing correlated in time; the tendency is specified for the supplied inputs, not by choosing a probability law for them.

## Depends on

- [Jin's linear ENSO oscillator](jin-recharge-oscillator-enso-model.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. For the constant-feedback comparison, Vialard and coauthors tuned $B$ to match the positive skewness of Niño-3 temperature anomalies (Fig. 12a, p. 19; Table 2, p. 20; §4.4, p. 21). They found that varying $b$ affected temperature skewness more than varying $B$ (§4.4, p. 22; Fig. 12b, p. 19). In a separate seasonal experiment they compared the lagged correlation of temperature with itself across starting months. Both their nonlinear model and the version with $B=b=c=0$ reproduced the loss of persistence for forecasts starting before boreal spring (§4.2, p. 20; Fig. 10, p. 18).

## Sources

- J. Vialard et al., [*The El Niño Southern Oscillation (ENSO) Recharge Oscillator Conceptual Model: Achievements and Future Prospects*](https://archimer.ifremer.fr/doc/00933/104441/118460.pdf), *Reviews of Geophysics* 63 (2025), e2024RG000843, published version, §3, pp. 11–14, Eqs. (1)–(2) and (4)–(6), Table 1; Table 2 and note, p. 20.
