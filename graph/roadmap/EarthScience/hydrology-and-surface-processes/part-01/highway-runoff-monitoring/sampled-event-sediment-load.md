# Sampled event load from a runoff record

A discharge reading represents a volume per unit time. Multiplying by its observation interval and the measured concentration gives a contribution in units of mass.

**Definition (sampled load on complete observations).** At one outlet, take a nonempty record of $n$ consecutive, disjoint observation intervals $I_0,\dots,I_{n-1}$ covering the event interval $[a,b]$ of the [event sediment load](event-sediment-load.md). Every row $i$, for $0\le i<n$, supplies a duration $h_i>0$ (s), a representative discharge $q_i\ge0$ (m³/s), and a representative suspended-sediment concentration $c_i\ge0$ (kg/m³). All readings are finite real numbers. The sampled event load, the numerator of the discrete EMC approximation in equation (1) of the source, is

$$
\widehat M=\sum_{i=0}^{n-1} c_i q_i h_i\quad\text{(kg)}.
$$

The durations need not be equal. This is an estimate of the [event sediment load](event-sediment-load.md), not an assertion that representative readings give its exact integral.

## Expansion: dry or incomplete field records

The published sum takes a concentration on **every** row. For field-book use, it has a zero-coefficient extension: if $q_i=0$, any finite concentration entered for that row would give $c_i q_i h_i=0$. Omitting that reading therefore gives the same mass as every completion. This algebra does not impute a measured concentration of zero. With a missing reading on a wet row, the coefficient is positive and different completions yield different masses. Report the full-record estimate as unavailable unless another estimation model is supplied. These missing-data rules are not part of the published definition.

To evaluate this extension, start with mass and volume zero. For each row add $v_i=q_i h_i$ to the volume; on a wet row add $c_i v_i$ to the mass, stopping if $c_i$ is missing. Dry rows leave both accumulators unchanged. On complete data this gives exactly the sum above. Under the empty-sum convention an empty observation period has zero sampled mass and volume; a positive-duration period with no observations is not an empty period. For positive total volume, the sampled concentration is mass divided by volume; otherwise no concentration is reported.

## When does the estimate equal the integral?

Under a rectangular model, $Q=q_i$ and $C=c_i$ almost everywhere on each wet interval and $Q=0$ almost everywhere on dry intervals. The observation intervals partition the event interval up to its endpoints, which have measure zero, so $CQ\,\mathbf 1_{[a,b]}=\sum_i CQ\,\mathbf 1_{I_i}$ almost everywhere, and the event load is the sum of the integrals over the intervals. The integral of each constant product is its value times the duration. The sum is also exact if all row volumes are exact and each wet-row concentration is the true volume-weighted interval mean. A grab sample, or the product of separately averaged concentration and discharge, does not guarantee either condition.

For an illustrative two-row record, take durations 10 s and 30 s, discharges 0.2 and 0.1 m³/s, and concentrations 0.10 and 0.02 kg/m³. The accumulator passes through (2 m³, 0.20 kg) and ends at (5 m³, 0.26 kg). The estimated concentration is 0.052 kg/m³, or 52 mg/L, not the unweighted sample mean of 60 mg/L.

## Depends on

- [Event sediment load](event-sediment-load.md)

## Proof depends on

- [Event sediment load](event-sediment-load.md)
- [Additivity of the integral of integrable functions](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md)

## Sources

- [*Effect of Urban Stormwater Road Runoff of Different Land Use Types on an Urban River in Shenzhen, China*](https://doi.org/10.3390/w11122545), *Water* 11 (2019), 2545, §2.3, equation (1). The numerator of its discrete approximation to EMC is the sum of $C_t Q_t\,\Delta t$ over observations. The extension above explains what changes when a reading is absent.
