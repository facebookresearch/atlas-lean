# Sampled event load from a runoff record

A flow reading has units of volume per time; a concentration reading has units of mass per volume. To estimate a load from a time series, a reading must represent a stated duration. Equally spaced samples are not required.

**Definition (sampled load).** At a single outlet, take an ordered record of $n$ disjoint, consecutive time intervals covering the monitored period. Row $i$, for $0\le i<n$, supplies its duration $h_i>0$ (s), representative discharge $q_i\ge 0$ (m³/s), and representative suspended-sediment concentration $c_i\ge0$ (kg/m³) on every row with $q_i>0$. Their values are finite real numbers. The sampled event load in kilograms is

$$
\widehat M=\sum_{0\le i<n,\ q_i>0}c_i q_i h_i.
$$

## How to evaluate a field record

Start with mass and volume both zero. In time order compute $v_i=q_i h_i$. For a dry row add nothing, whether or not a concentration was recorded. For a wet row add $v_i$ to volume and $c_i v_i$ to mass. After $k$ complete rows the two accumulators are the volume and mass sums over precisely the first $k$ rows. A wet row with no concentration is outside the definition: report the load as unavailable for the full record, not as though that row were dry. The empty record represents an empty observation period, not a positive-duration period with missing data. Empty and all-dry records have zero mass and volume and no reported concentration. If total volume is positive, divide the mass sum by the volume sum for the sampled concentration, in kg/m³.

## What is exact?

For a rectangular model in which $Q=q_i$ and $C=c_i$ almost everywhere on each wet interval and $Q=0$ almost everywhere on dry intervals, the sum equals the [event sediment load](event-sediment-load.md): the integral of each constant product is its value times the duration. More generally it is exact if the row volumes are exact and the wet-row concentrations are the actual volume-weighted interval means. A grab sample, or even a time mean of concentration times a separately averaged discharge, does not guarantee that equality. The algorithm makes no assumption about flow outside the monitored period.

For an illustrative two-row record, take durations 10 s and 30 s, discharges 0.2 and 0.1 m³/s, and concentrations 0.10 and 0.02 kg/m³. The accumulator passes through (2 m³, 0.20 kg) and ends at (5 m³, 0.26 kg). The estimated concentration is 0.052 kg/m³, or 52 mg/L, not the unweighted sample mean of 60 mg/L.

## Depends on

None.

## Proof depends on

- [Event sediment load and finite interval accounting](event-sediment-load.md)

## Sources

- [*Effect of Urban Stormwater Road Runoff of Different Land Use Types on an Urban River in Shenzhen, China*](https://doi.org/10.3390/w11122545), *Water* 11 (2019), 2545, §2.3, equation (1). The numerator of the discrete approximation is the sum of $C_t Q_t\,\Delta t$. Row durations and a dry-row convention specify how to evaluate that expression; the source does not assert exactness for arbitrary measurements.
