# Cloud work and the time scale of convective adjustment

What adjusts when a cloud ensemble responds to large-scale forcing? This node concerns the Arakawa–Schubert closure by cloud type and the relation of that adjustment to [parcel CAPE](cape-cin-and-parcel-updraft-bound.md). It distinguishes a balance of rates from a constraint on how much energy the parcel has available.

## Depends on

- [Parcel CAPE, inhibition and updraft speed](cape-cin-and-parcel-updraft-bound.md)
- [Saturation mixing ratio, specific humidity, and virtual temperature](saturation-mixing-ratio-and-specific-humidity.md)
- [Saturation energy balance for a neutral entraining plume](neutral-entraining-plume.md)
- [Equivalent potential temperature of moist air](equivalent-potential-temperature.md)
- [Saturation entropy profile in a linearised convection model](strict-convective-quasi-equilibrium.md)

## Proof depends on

- [Clausius–Clapeyron derivative of saturation vapour pressure](../saturation-vapour-pressure/has-deriv-at-saturation-pressure.md)

## Expansion

- Specify the cloud work function for an entraining cloud type, the mass-flux normalization and the interaction between types. Separate the balance for active types from the choice of nonnegative cloud-base fluxes.
- Compare the two diagnostics in Singh and O'Gorman's Fig. 1a. For the cloud statistic, require cloud water content above $0.01\,\mathrm{g\,kg^{-1}}$ and upward speed above $2\,\mathrm{m\,s^{-1}}$. At each height, average the selected updrafts' buoyancy against a reference state averaged over space and time. Integrate over just those levels with a positive result.
- For parcel CAPE in Fig. 1a, initialise an undiluted pseudoadiabatic ascent at the bottom model level using its averages of specific humidity and temperature. Use the simulation's mixed-phase treatment from 233.15 to 273.15 K. Integrate the positive part of parcel buoyancy up to the upper-tropospheric neutral level, where parcel virtual temperature matches the simulation profile averaged horizontally and over time (§2, paragraph 8 and Fig. 2 caption).
- For the separate temperature estimate in (3)–(4), use the [neutral plume balance](neutral-entraining-plume.md), neglecting virtual temperature effects. Compare the environment with an undiluted parcel conserving moist static energy. Start parcel and plume in the same state and follow the same ascent to their common cloud base at height $z_b$. Take both ascents to be saturated above it. Match the saturation moist static energies of parcel and environment at the base: $h_u^*(z_b)=h_e^*(z_b)$.
- Integrate (3) from $z_b$ to height $z>z_b$. Set entrainment to zero below cloud base and to a constant above it. For ambient specific humidity $q_e$, saturation value $q_e^*>0$ and fixed ambient relative humidity $R_e\simeq q_e/q_e^*$, use $q_e^*-q_e\simeq (1-R_e)q_e^*$.
- For the denominator in (4), compare parcel temperature $T_u>0$ with plume temperature $T_e>0$ (also the ambient temperature) at the same height and pressure $p>0$. Write $\Delta T=T_u-T_e$, let $q^*(T,p)$ be saturation specific humidity at temperature $T$ and pressure $p$, and put $q_e^*=q^*(T_e,p)$. With constant positive isobaric specific heat $c_p$, latent heat for vaporization $L_v$ and water vapour gas constant $R_v$, retain only first order in $\Delta T$. In the dilute limit (saturation vapour pressure much smaller than $p$), use the following approximation for the fixed-pressure slope $S_e$ at $T_e$ (§3.1, paragraph 12):

    $$
    h_u^*-h_e^*\simeq (c_p+L_v S_e)\,\Delta T,\qquad
    S_e=\frac{\partial q^*}{\partial T}(T_e,p)\simeq \frac{q_e^* L_v}{R_v T_e^2}.
    $$

    Evaluate the factor $1+L_v S_e/c_p$ at $z$, outside the height integral.
- Distinguish that estimate from the detailed plume calculation in Fig. 1. Supply the latter's upper cutoff from the simulation: either the parcel's neutral level (panel a) or the anvil detrainment level (panel b), identified by the peak in cloud ice concentration averaged horizontally and over time.
- For a specified adjustment model, distinguish finite relaxation from the saturation entropy profile constraint. State precisely how changes in subcloud equivalent potential temperature affect layer thickness. Give a level-by-level linear response of virtual temperature only with a source for the vertical profile and its assumptions.

## Remarks

The source's claims beyond the statement above. Emanuel distinguishes the balance of production and consumption rates from specifying the magnitude of CAPE (§7.3.2, p. 191). Emanuel, Neelin and Bretherton relate variations of entropy below cloud base to changes in the thickness of the whole convecting layer through an approximate relation (§4, p. 1123, (19)).

## Sources

- K. A. Emanuel, J. D. Neelin and C. S. Bretherton, [*On large-scale circulations in convecting atmospheres*](https://texmex.mit.edu/pub/emanuel/PAPERS/enb.pdf), Quarterly Journal of the Royal Meteorological Society 120 (July 1994), §3, pp. 1120–1121, (11)–(13) and discussion of inversion; §4, pp. 1122–1123, (14)–(19) (entropy and thickness).
- K. Emanuel, [*Quasi-Equilibrium Dynamics of the Tropical Atmosphere*](https://texmex.mit.edu/pub/emanuel/PAPERS/chapter7.pdf), in *The Global Circulation of the Atmosphere*, Princeton University Press (2007), chapter PDF dated 5 April 2007, §7.3.2, p. 191 (rate balance; strict and relaxed closures).
- M. S. Singh and P. A. O'Gorman, [*Influence of entrainment on the thermal stratification in simulations of radiative-convective equilibrium*](https://pog.mit.edu/src/singh_entrainment_2013.pdf), Geophysical Research Letters 40 (27 August 2013), §2, Figs. 1–2 and paragraphs 8–9, pp. 4399–4400 (sampling, ice treatment and neutral level); §3.1, paragraphs 11–14, p. 4400, (1)–(4) (neutral environment, humidity approximation and temperature estimate); §3.2, paragraphs 15–16, pp. 4400–4401 (initialisation and two upper cutoffs). The expansion spells out the base matching implicit in (4), using the common starting data in paragraphs 8 and 15. It writes $q_e$ for the paper's $q_{ve}$ and $T_e$ for the plume temperature in (4). The slope notation makes explicit the dilute approximation implicit in the paper's Clausius–Clapeyron linearisation, not an exact derivative formula for specific humidity.
- M. S. Singh and P. A. O'Gorman, [*Influence of entrainment on the thermal stratification in simulations of radiative-convective equilibrium*, supplementary information](https://pog.mit.edu/src/singh_entrainment_supp_2013.pdf), Geophysical Research Letters 40 (2013), §S2, PDF pp. 2–3, saturation pressure and phase partition formulas (mixed-phase interval in the model).
- Background: A. Arakawa and W. H. Schubert, *Interaction of a Cumulus Cloud Ensemble with the Large-Scale Environment, Part I*, Journal of the Atmospheric Sciences 31 (1974), pp. 674–701 (not read; unverified).
