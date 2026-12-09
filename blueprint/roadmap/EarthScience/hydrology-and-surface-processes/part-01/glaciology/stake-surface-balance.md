# Measuring surface balance at a stake

**Definition (point surface balance).** Over one stated interval, the surface balance at a point is `$b=c+a$` in metres water equivalent, where `$c\geq0$` is surface accumulation and `$a\leq0$` is signed surface ablation. All scalar quantities are real numbers. For a single material added or removed, the stake estimate is

$$
\widehat b=\frac{\rho}{\rho_w}(d_0-d_1).
$$

This uses the water-equivalent conversion applied algebraically to the signed thickness change `$d_0-d_1$`, including negative changes for material removal.

Here `$d_0,d_1$` are corrected vertical distances in metres measured down from the same stable stake top to the initial and final surfaces; their difference must be corrected for any settling below the initial surface or slippage of the stake. Using upward vertical elevations `$z_{\mathrm{top}},z_0,z_1$` in metres in a common datum, the same stable stake top has elevation `$z_{\mathrm{top}}$`, and the corrected distances satisfy `$d_0=z_{\mathrm{top}}-z_0$` and `$d_1=z_{\mathrm{top}}-z_1$`. The equations take already corrected elevations and distances as inputs; they do not specify the correction procedure. The changed material has positive mean bulk density `$\rho>0$` in kg/m³, and `$\rho_w=1000$` kg/m³.

## Expansion

Statement prerequisites:

- [Snow, firn, ice and water equivalent](layer-water-equivalent.md)

Proof prerequisites:

- [Snow, firn, ice and water equivalent](layer-water-equivalent.md)

## Sources

- Cogley et al., [*Glossary of Glacier Mass Balance and Related Terms* (2011), “Stake,” figure 13 and its continuation, pp. 86–87](https://pure.manchester.ac.uk/ws/portalfiles/portal/37902520/FULL_TEXT.PDF#page=96). This is the one-material case of the signed height difference and vertically averaged density; the entry gives the field corrections.
- Cogley et al., [§3.1, “Sign convention”](https://pure.manchester.ac.uk/ws/portalfiles/portal/37902520/FULL_TEXT.PDF#page=13), [§§4.2–4.5, table 1 and equation (12)](https://pure.manchester.ac.uk/ws/portalfiles/portal/37902520/FULL_TEXT.PDF#page=16), and entries [“Ablation” and “Accumulation,” pp. 21–22](https://pure.manchester.ac.uk/ws/portalfiles/portal/37902520/FULL_TEXT.PDF#page=31), for surface terms, their signs, and the distinction from seasonal balances.
- USGS, [Gulkana Glacier, 1996 balance year, table 7, p. 15](https://pubs.usgs.gov/wri/wri034095/pdf/wrir.03-4095.pdf#page=25), for an actual field sheet separating corrected stake height, pit and probe depths, and measured or estimated densities.
