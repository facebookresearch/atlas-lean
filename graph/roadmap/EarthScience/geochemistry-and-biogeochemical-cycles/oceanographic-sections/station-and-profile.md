# Read a station and a vertical profile

Find bottle 36 from cast 1 at station 221 in the [CCHDO example bottle file](https://archive.cchdo.io/whpo.ucsd.edu/exchange/example_hy1.csv), Pacific section P16C. Three numbers on that row describe quite different things: 9.1 dbar is pressure at bottle closure, 3596 m is reported depth **to the bottom**, and 36 is the bottle identifier. Only one of these identifies the bottle within the cast.

## Read the measurements, not just the numbers

| Quantity | Bottle 36 | What to retain |
| --- | ---: | --- |
| Bottle salinity (`SALNTY`) | 36.0125 | Practical Salinity, PSS-78; parameter flag 2 |
| Dissolved oxygen (`OXYGEN`) | 211.3 | µmol/kg of water; parameter flag 2 |
| Sensor oxygen (`CTDOXY`) | −999.0 | Missing in this file, not zero or a negative concentration |

In the same cast, bottle 35 closed at 39.0 dbar. These two rows help form a **profile**, a set of measurements at different pressures at one station. Keep cruise, station, cast, sample or bottle identifier, time, position, pressure, units and flags together. The [geodetic latitude](../../geophysical-data-and-inversion/coordinates-mapping-and-surveying/geodetic-latitude.md) of a station is an angle, not distance along the ship's track. To draw a **section**, arrange profiles by position along a transect and retain the occupation times. Blank space between bottles is not a measurement; a single crossing cannot separate change over time from change along the track.

## Which physical question are you asking?

- **Is the column stably stratified?** The [linear Boussinesq density profile](../../geophysical-fluid-dynamics/buoyancy-frequency-of-a-stratified-ocean/brunt-vaisala-from-gradient.md) relates its vertical gradient to buoyancy frequency. Height in that model increases upward; pressure on a cast normally increases downward. Two salinities alone are not a density profile.
- **What current would balance a pressure gradient?** The [geostrophic velocity](../../geophysical-fluid-dynamics/geostrophic-balance/geostrophic-velocity.md) uses a *horizontal* pressure gradient and nonzero Coriolis parameter. Pressure increasing down one cast is not that input.
- **Which way does a model overturn?** [Stommel's transport sign](../../geophysical-fluid-dynamics/stommel-s-thermohaline-box-model/stommel-exchange-sign.md) compares thermal and haline density contrasts in two boxes. A box transport is not the fraction of a particular bottle that came from one water mass.

**Field notebook.** Report the oxygen measurement with its sample identifier and basis. For the next observation, use the station, cast, bottle and time to tell whether it is a second sample from this profile, another profile along the section, or a repeat visit. Pressure alone cannot distinguish these cases.

## Sources

- G. K. Vallis, [*Atmospheric and Oceanic Fluid Dynamics*, 2nd ed.](https://assets.cambridge.org/97811070/65505/frontmatter/9781107065505_frontmatter.pdf), §§2.4, 2.8 and 2.10 (Boussinesq approximation, geostrophic balance and parcel stability); H. Stommel, [“Thermohaline Convection with Two Stable Regimes of Flow”](https://doi.org/10.3402/tellusa.v13i2.9491), abstract and opening discussion, p. 224, on opposing thermal and haline density contrasts.
- Swift and Diggs, [*Improved Exchange Format for Hydrographic Data*, 12 September 2001](https://archive.cchdo.io/whpo.ucsd.edu/exchange/exchange_format_desc.htm), “Format description for WHP-exchange bottle data,” Tables 1–3: identifiers, missing data, pressure at closure and parameter units. The example's units row identifies its particular salinity scale.
- Segar, [*Introduction to Ocean Sciences*, 6th ed., §8.15, “Tracing Water Masses”](https://geo.libretexts.org/@go/page/45577), “TS Diagrams,” Fig. 8-29: depth profiles at one station and comparisons across stations.
