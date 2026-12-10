# Event-mean concentration is a volume-weighted mean

Two samples collected an hour apart do not necessarily represent equal amounts of water. Event-mean concentration gives each unit of runoff the same weight, rather than each sample or hour.

**Definition.** Use the event interval $[a,b]$, outlet, discharge $Q$ and [sediment load](event-sediment-load.md) $M$ from the load definition. Define its runoff volume in m³ by $V=\int_a^b Q(t)\,dt$ and assume $V>0$. The **event-mean concentration** (EMC), in kg/m³, is

$$
C_{\mathrm{event}}=\frac{M}{V}.
$$

## Volume weighting

**Remark.** Partition the event into finitely many disjoint intervals. On interval $I_i$, let $V_i=\int_{I_i} Q(t)\,dt$; if $V_i>0$, let $c_i$ be its sediment mass divided by $V_i$. Additivity gives $V=\sum_i V_i$. Substituting the interval expression for the load gives

$$
C_{\mathrm{event}}=\sum_{i:V_i>0}\frac{V_i}{V}\,c_i.
$$

The concentration map is defined on positive-volume events only; a zero extension of the quotient is not an observed concentration. In a piecewise interface, return no value when $V=0$, even though the load then equals zero. Dry subintervals have no weight. If only part of an event was measured, the ratio for that part is not by itself the EMC for the whole event.

## A time average that gives the wrong load

Suppose the concentration is constant within each of two equal-duration intervals. The first carries 1 m³ at 200 mg/L, the second 3 m³ at 50 mg/L. The load is $200+150=350$ g, so the volume-weighted concentration is **87.5 mg/L**. The time mean is **125 mg/L**; multiplying it by 4 m³ would predict 500 g. These are illustrative values. With constant discharge the time and volume weights agree, but one cannot assume that from regularly spaced sampling times.

## Depends on

- [Event sediment load](event-sediment-load.md)

## Proof depends on

- [Event sediment load](event-sediment-load.md)

## Sources

- [*Effect of Urban Stormwater Road Runoff of Different Land Use Types on an Urban River in Shenzhen, China*](https://doi.org/10.3390/w11122545), *Water* 11 (2019), 2545, §2.3, equation (1): event load divided by event volume and its flow-weighted interpretation.
