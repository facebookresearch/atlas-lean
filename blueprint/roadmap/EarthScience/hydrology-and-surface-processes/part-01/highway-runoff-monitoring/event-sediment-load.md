# Event sediment load summed over runoff volume increments

A runoff event carries sediment through an outlet. Its load is a mass, not a concentration: an interval of dilute but high flow can carry more sediment than a short, concentrated pulse.

**Definition.** Fix one outlet, one suspended-sediment concentration measure and a bounded event interval $[a,b]$, with $a<b$. Use Lebesgue time measure restricted to $[a,b]$. Let discharge $Q(t)$ in m³/s and concentration $C(t)$ in kg/m³ be finite, measurable and nonnegative, with $Q$ and $CQ$ integrable. The **event sediment load** in kilograms is

$$
M=\int_a^b C(t)Q(t)\,dt.
$$

## Accounting over subintervals

**Remark.** The two endpoints have Lebesgue measure zero, so changing finite values of $Q$ or $C$ there cannot change the integrals of $Q$ or $CQ$. Take $n\ge1$ and a strictly increasing sequence $a=t_0<\dots<t_n=b$. For $0\le i<n$ use $I_i=(t_i,t_{i+1}]$; these intervals cover the event except for the null endpoint $a$. Let $V_i$ be the integral of discharge over $I_i$. On each interval with $V_i>0$, let $c_i$ be the interval sediment mass divided by $V_i$. Then $M=\sum_{i:V_i>0} c_i V_i$: write the integrand as the finite sum of its interval restrictions extended by zero and apply integral additivity, and a zero-volume interval carries no mass since its nonnegative discharge vanishes almost everywhere. No concentration reading is needed for a dry interval. If the whole period is dry, its load is zero.

## From samples to a mass estimate

If a flow-proportional composite represents an interval with $V_i>0$, multiplying its measured concentration by $V_i$ gives an estimate of that interval's mass. The [sampled load algorithm](sampled-event-sediment-load.md) gives the finite observation model; it does not turn an unmeasured wet interval into a dry one. Report the coverage or state the extra model used to estimate missing load. Keep laboratory measures distinct: a suspended-sediment concentration and a total suspended solids result are not automatically interchangeable.

One mg/L is one g/m³, so 20 mg/L over 3 m³ represents 60 g, not 60 kg. This is a unit-conversion example, not a field observation.

## Depends on

None.

## Proof depends on

- [Additivity of the integral of integrable functions](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md)
- [A nonnegative function with integral zero vanishes almost everywhere](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-eq-zero-iff.md)

## Sources

- [*Effect of Urban Stormwater Road Runoff of Different Land Use Types on an Urban River in Shenzhen, China*](https://doi.org/10.3390/w11122545), *Water* 11 (2019), 2545, §2.3, equation (1): the numerator integrates concentration times discharge. The partition formula is its finite-additivity form.
- Smith, Spaetzel and Woodford, [USGS Scientific Investigations Report 2023–5127](https://doi.org/10.3133/sir20235127), “Analysis Methods” and “Event-Mean Concentrations and Loads,” for a field application and its sampling limits.
