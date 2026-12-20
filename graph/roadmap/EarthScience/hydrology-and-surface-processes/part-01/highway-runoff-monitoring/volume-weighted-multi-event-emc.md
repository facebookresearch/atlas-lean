# Pooling concentrations across runoff events

Should a 100 m³ storm and a 900 m³ storm count equally? That depends on whether you are averaging the storms or the water they discharged. This worksheet applies a pooled-rate identity to suspended sediment at one outlet.

## Read the existing identity in runoff units

In the [ratio of totals](../../../../Biology/population-dynamics/structured-population-models-and-demography/life-tables-and-direct-standardization/crude-rate-central-death-rate.md), take the categories to be a finite, nonempty set of disjoint monitored runoff events. For event $i$, substitute its sediment load in kilograms for $D_i$, its positive runoff volume in cubic meters for $N_i$, and its [event-mean concentration](event-mean-concentration.md) in kg/m³ for the category rate. Use the same outlet, measurement basis and constituent throughout.

The [share-weighted form](../../../../Biology/population-dynamics/structured-population-models-and-demography/life-tables-and-direct-standardization/crude-rate-eq-sum-population-share-mul.md) then gives each event its fraction of total runoff volume. Together, the two readings say how to compute the same pooled concentration in two ways: divide total sediment mass by total water volume, or weight the event concentrations by their volume shares. The demographic application supplies the algebra, not a physical model of runoff. The ratio here is undefined if there is no water.

## Two storms on a worksheet

Suppose a 100 m³ event has an EMC of 300 mg/L, and a 900 m³ event has an EMC of 50 mg/L. Their masses are 30 kg and 45 kg. The pooled concentration is 75 kg per 1,000 m³, or **75 mg/L**. The volume shares give the same answer: $0.1(300)+0.9(50)=75$ mg/L.

An unweighted average gives **175 mg/L**. It answers a different question: the expected concentration of a storm selected with equal probability from these two events. Neither calculation estimates the load of an unobserved storm. The numbers are illustrative; [the pavement capstone](civil-environmental-highway-capstone.md) uses field observations.
