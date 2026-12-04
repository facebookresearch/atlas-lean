# Event-mean concentration is a volume-weighted mean

Two samples collected an hour apart do not necessarily represent equal amounts of water. Event-mean concentration gives each unit of runoff the same weight, rather than each sample or hour.

**Definition.** For one runoff event at one outlet, let $M$ be its [sediment load](event-sediment-load.md) in kg and $V>0$ its runoff volume in m³ over the same interval. For a finite partition, write $V_i$ for each interval's volume and $c_i$ for the flow-weighted concentration on each positive-volume interval. The **event-mean concentration** (EMC), in kg/m³, is

$$
C_{\mathrm{event}}=\frac{M}{V}.
$$

## Volume weighting

**Remark.** With $V=\sum_i V_i$, substituting the interval expression for the load gives

$$
C_{\mathrm{event}}=\sum_{i:V_i>0}\frac{V_i}{V}\,c_i.
$$

Zero-volume intervals have no weight; if the whole event has zero volume, its concentration is undefined, not zero. If only part of an event was measured, the ratio for that part is not by itself the EMC for the whole event.

## A time average that gives the wrong load

Suppose the concentration is constant within each of two equal-duration intervals. The first carries 1 m³ at 200 mg/L, the second 3 m³ at 50 mg/L. The load is $200+150=350$ g, so the volume-weighted concentration is **87.5 mg/L**. The time mean is **125 mg/L**; multiplying it by 4 m³ would predict 500 g. These are illustrative values. With constant discharge the time and volume weights agree, but one cannot assume that from regularly spaced sampling times.

## Depends on

- [Event sediment load](event-sediment-load.md)

## Proof depends on

- [Event sediment load](event-sediment-load.md)

## Sources

- [*Effect of Urban Stormwater Road Runoff of Different Land Use Types on an Urban River in Shenzhen, China*](https://doi.org/10.3390/w11122545), *Water* 11 (2019), 2545, §2.3, equation (1): event load divided by event volume and its flow-weighted interpretation.
