# Forced expiratory volumes from a volume–time trace

A spirometer records cumulative expired volume. Forced vital capacity (FVC) describes the whole forced expiration; forced expiratory volume in one second (FEV₁) describes how much of that volume has left by a specified time. Neither quantity is a flow rate.

Take a complete acceptable forced expiration starting at maximal inspiration. Let $V(t)$ be the cumulative expired volume from that initial lung volume, reported in liters at BTPS (body temperature, ambient barometric pressure, saturated with water vapor). Use the standard's back-extrapolated time origin: the tangent at peak expiratory flow on the volume–time plot meets the time axis ($V=0$) at time $t_0$. At $t_0$ the actual trace can already have positive volume. Let $t_e$ be the end of forced expiration.

**Definition.** For $t_e\ge t_0+1\,\mathrm{s}$, the forced-expiratory volume record of this trace is the ordered pair $(\mathrm{FEV}_1,\mathrm{FVC})$ with coordinates

$$
\mathrm{FEV}_1=V(t_0+1\,\mathrm{s}),\qquad \mathrm{FVC}=V(t_e).
$$

Do not subtract $V(t_0)$ from the first reading: the back-extrapolated volume is included. For example, if the trace reads 0.08 L at time zero, 2.80 L one second later and 3.60 L at the end, FEV₁ is 2.80 L, not 2.72 L. This description assumes an acceptable start and end and an interval long enough for this reading; it is not a rule for salvaging an incomplete trace.

## Depends on

None.

## Proof depends on

None; these are measurement definitions.

## Sources

- B. L. Graham et al., [Standardization of Spirometry 2019 Update](https://doi.org/10.1164/rccm.201908-1590ST), Introduction (definitions of FVC and FEV₁), “Within-Maneuver Evaluation” (Figure 1 and the paragraph defining Time 0), and “BTPS Adjustment” (reporting conditions).
