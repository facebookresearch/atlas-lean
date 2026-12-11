# Jin recharge-oscillator model for ENSO

Jin's recharge-oscillator model is a two-dimensional linear coupled ocean–atmosphere dynamical system for eastern equatorial Pacific sea-surface temperature and warm-water-volume anomalies that captures the phase transition between El Nino and La Nina via meridional Sverdrup discharge and recharge.

Let $T_E(t)$ denote the eastern equatorial Pacific sea-surface temperature anomaly and let $h_W(t)$ denote the western (or zonally averaged) equatorial thermocline depth anomaly. Let $R \in \mathbb{R}$ be the [Bjerknes positive feedback](bjerknes-positive-ocean-atmosphere-feedback.md) net growth-rate parameter, let $F_1 > 0$ be the thermocline-feedback sensitivity of eastern SST to $h_W$, let $F_2 > 0$ be the rate of poleward [Sverdrup mass discharge](../sverdrup-balance/sverdrup-transport.md) induced by wind-stress curl anomalies during warm events, and let $\varepsilon_h > 0$ be the thermocline damping rate.

The **linear Jin recharge-oscillator equations** are

$$
\frac{dT_E}{dt} = R\,T_E + F_1\,h_W, \qquad \frac{dh_W}{dt} = -F_2\,T_E - \varepsilon_h\,h_W.
$$

Warm eastern SST ($T_E > 0$) excites westerly wind anomalies whose off-equatorial curl drives poleward Sverdrup transport ($-F_2 T_E < 0$), discharging equatorial warm water ($h_W$ decreases) until the shoaled thermocline ($F_1 h_W < 0$) cools the eastern Pacific and reverses the cycle into La Nina.

## Depends on

- [Bjerknes positive ocean–atmosphere feedback in the equatorial Pacific](bjerknes-positive-ocean-atmosphere-feedback.md)
- [Sverdrup balance gives the meridional transport](../sverdrup-balance/sverdrup-transport.md)

## Proof depends on

None.

## Sources

- F.-F. Jin, *An equatorial ocean recharge paradigm for ENSO. Part I: Conceptual model*, J. Atmos. Sci. 54(7) (1997), 811–829, Section 2, [DOI:10.1175/1520-0469(1997)054<0811:AEORPF>2.0.CO;2](https://doi.org/10.1175/1520-0469(1997)054<0811:AEORPF>2.0.CO;2).
- A. Timmermann et al., *El Nino–Southern Oscillation complexity*, Nature 559 (2018), 535–545, [DOI:10.1038/s41586-018-0252-6](https://doi.org/10.1038/s41586-018-0252-6).
