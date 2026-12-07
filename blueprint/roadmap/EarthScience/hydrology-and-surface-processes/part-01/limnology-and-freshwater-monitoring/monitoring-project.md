# Monitor a tributary and its receiving lake

How much of a constituent is in a lake now, and how much passed its inlet last hour? Use the same constituent and mass units for both questions. One answer describes a standing stock; the other describes transport across a boundary during an interval.

## Hand in a monitoring record

1. **Map the system.** Draw the catchment divide, inflowing stream, outlet, lake shoreline and sampling stations. Choose a common survey date and water level. Label the organisms or habitats your observations do and do not cover.
2. **Estimate the lake inventory.** Give depth bands, their mapped volumes and the sampling design for each layer mean. Retain depth, analytical basis, units and missing values. Show the volume-weighted result and the unweighted result side by side. If one band is unsampled, report the observed inventory separately; a whole-lake value needs an explicitly justified estimate for the missing band.
3. **Estimate the tributary input.** Record discharge and a concentration representative of the water crossing the inlet (flow-weighted across the section if necessary). Cover the same time interval for both. An inlet bottle is not itself a load: multiply discharge by concentration for a mass rate, then integrate over the interval. Explain any interpolation between visits.
4. **Interpret the response.** Choose two visits or seasons and one indicator, such as deep oxygen or plankton composition. Give one candidate mechanism, a competing explanation, and a measurement that could distinguish them. State separately what was observed, what was calculated, and what is still a hypothesis.

## Worked handoff

Use the [illustrative oxygen survey](two-layer-concentration.md): the lake holds **5.2 kg of dissolved oxygen at the survey instant**. For one illustrative hour preceding the survey, suppose a monitored inlet pulse held steady at 20 L/s with a flow-representative oxygen concentration of 5 mg/L. No such discharge is assumed for the rest of the day. Its incoming rate was 100 mg/s; in 3600 s it carried **0.36 kg** across that section. These inlet data are illustrative too. They cannot tell us the lake's inventory an hour earlier or later: outflow, other exchange, reaeration and biological production or consumption have not been measured. The inlet concentration does not belong in the lake's volume average as a third bottle.

In a real report, repeat the comparison under a changed sampling assumption, such as a nearshore region whose oxygen differs from the central profile. Include one map, two annotated profiles or visit records, the calculation with units, and a one-paragraph interpretation that identifies what additional data would be needed to assign a cause.

## Sources

- USGS, [*Lakes and Reservoirs* (2018), §§4.1–4.2, 6.3.1 and 7.0](https://pubs.usgs.gov/tm/09/a10/tm9a10.pdf): study objectives, sampling design, profiles and water-column sampling.
- USGS, [*Streamflow and Nutrient Fluxes of the Mississippi–Atchafalaya River Basin*, “Methods Used to Estimate Nutrient Fluxes,” Introduction, eq. (1)](https://pubs.usgs.gov/of/2007/1080/of-2007-1080/methods.html): time-integrated concentration times discharge and the gap left by infrequent concentration samples. The example applies this transport accounting to dissolved oxygen entering the lake, not to oxygen production inside it.
- Zhang and Hirsch (2019), [“River Water-Quality Concentration and Flux Estimation Can be Improved by Accounting for Serial Correlation Through an Autoregressive Model,” §1, Introduction](https://doi.org/10.1029/2019WR025338): concentration, discharge and the sampling-frequency mismatch in flux estimation.
- IUPAC, [*Gold Book*, 5th ed., “mass concentration”](https://goldbook.iupac.org/terms/view/M03713): the dimensional basis for converting the measured water volume to constituent mass.
