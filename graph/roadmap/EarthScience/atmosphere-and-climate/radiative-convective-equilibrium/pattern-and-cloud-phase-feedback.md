# Warming patterns, cloud phase and state-dependent feedback

This node connects the [response per degree of ice-free ocean warming](ocean-warming-pattern-response.md) to effective radiative feedback per degree of global surface warming. It separates two comparisons: different warming patterns in one reference climate, and the same pattern in different reference climates.

## Depends on

- [Green’s-function flux response to an ocean warming pattern](ocean-warming-pattern-response.md)
- [Linear climate feedback decomposition and feedback gain](linear-climate-feedback-decomposition.md)

## Proof depends on

None.

## Expansion

Specify how land and sea ice enter the global temperature change $\Delta T$. If the mean perturbation over ice-free water vanishes but $\Delta T\ne0$, form the global ratio from the flux change $L(x)$ for the ocean pattern $x$ and $\Delta T$ directly, without dividing by ocean warming first. Distinguish this ratio from a derivative along a warming path and from a regression slope over a specified period. Use the sign convention of the linear feedback decomposition.

For the comparison across reference climates, use the HadAM3 experiment in Bloch-Johnson et al. (§§3.1–3.2.2, Fig. 4). Apply identical monthly sea temperature anomalies from AMIP for 1871–2015, relative to 1971–2020, with forcing agents at preindustrial values. Change both monthly control fields, sea surface temperature and ice fraction, from the HadCM3 preindustrial control to the 1971–2020 AMIP climatology. Keep ice at the respective control values within each experiment.

Do not attribute a difference between these controls to cloud phase alone. Require a separate comparison isolating the partition of cloud water between liquid and ice, and a source for how that partition affects the radiative response.

## Sources

- J. Bloch-Johnson et al., [*The Green’s Function Model Intercomparison Project (GFMIP) Protocol*](https://centaur.reading.ac.uk/115194/), J. Adv. Model. Earth Syst. 16 (2024), e2023MS003700, §1, p. 2 (global feedback); §2, pp. 4–7, in particular (5) (ocean domain and flux estimate); §3.1, pp. 9–10 (anomalies and forcing); §3.2.1, pp. 11–12, Fig. 4a–h (two controls); §3.2.2, p. 12 (preindustrial forcing in the HadAM3 tests).
- A. Modak and T. Mauritsen, [*Better-constrained climate sensitivity when accounting for dataset dependency on pattern effect estimates*](https://acp.copernicus.org/articles/23/7535/2023/acp-23-7535-2023.pdf), Atmos. Chem. Phys. 23 (2023), §2, p. 7536, Fig. 1 on p. 7537, §§3–4.1, pp. 7537–7539 (feedback slopes and choice of experiments).
- S. C. Sherwood et al., [*An Assessment of Earth’s Climate Sensitivity Using Multiple Lines of Evidence*](https://agupubs.onlinelibrary.wiley.com/doi/10.1029/2019RG000678), Rev. Geophys. 58 (2020), e2019RG000678, §§3 and 5 (not read; unverified).
