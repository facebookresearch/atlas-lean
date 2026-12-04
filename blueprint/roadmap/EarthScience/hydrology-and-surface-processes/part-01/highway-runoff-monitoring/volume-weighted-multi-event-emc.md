# Pooling concentrations across runoff events

A small storm and a large storm count equally in a list of events but not in a volume of water. Pooling the water gives a volume-weighted mean of the storm concentrations.

**Theorem.** Consider a nonempty finite set of disjoint monitored events at one outlet. Use the same constituent, measurement basis and units throughout. Write $V_i>0$ for each event's runoff volume, $M_i\ge 0$ for its mass, and $c_i=M_i/V_i$ for its [event-mean concentration](event-mean-concentration.md). Define the pooled concentration over their union to be total mass divided by total volume. Then

$$
\frac{\sum_i M_i}{\sum_j V_j}=\sum_i \frac{V_i}{\sum_j V_j}\,c_i.
$$

## Derivation

The total volume is positive. Substitute $M_i=V_i c_i$ into the numerator and distribute division by the common denominator through the finite sum. The weights add to one. Equal event volumes are sufficient, not necessary, for the unweighted mean to agree: equal concentrations also give agreement regardless of the event sizes.

## Two storms on a worksheet

Suppose a 100 m³ event has an EMC of 300 mg/L, and a 900 m³ event has an EMC of 50 mg/L. Their masses are 30 kg and 45 kg. The pooled concentration is 75 kg per 1,000 m³, or **75 mg/L**. An unweighted average gives **175 mg/L**, which answers a different question: the expected EMC when choosing one of these two events with equal probability. Neither calculation supplies loads for storms outside the record.

## Depends on

- [Event-mean concentration](event-mean-concentration.md)

## Proof depends on

- [Event-mean concentration](event-mean-concentration.md)

## Sources

- [*Effect of Urban Stormwater Road Runoff of Different Land Use Types on an Urban River in Shenzhen, China*](https://doi.org/10.3390/w11122545), *Water* 11 (2019), 2545, §2.3, equation (1). Pooling disjoint event masses and volumes is the finite-sum consequence derived above; the worksheet values are illustrative, not measurements from the study.
