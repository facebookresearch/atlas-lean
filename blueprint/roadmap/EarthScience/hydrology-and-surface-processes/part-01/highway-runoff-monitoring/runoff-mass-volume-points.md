# Cumulative sediment mass versus cumulative runoff volume

Two storms can have the same total mass and volume yet carry their sediment at different times. A mass–volume plot keeps the time order and asks how much of the event's sediment has left when a given share of its water has passed.

**Definition (sampled mass–volume points).** Use one complete [sampled runoff record](sampled-event-sediment-load.md) at one outlet. Write $v_i=q_i h_i$ for the volume of row $i$ and $m_i=c_i v_i$ for its sediment mass on a wet row, with $m_i=0$ on a dry row. Let $V=\sum_{i=0}^{n-1}v_i$ and $M=\sum_{i=0}^{n-1}m_i$. Require **both** $V>0$ and $M>0$. The mass–volume points, in chronological order, are the following $n+1$ dimensionless pairs, including the empty prefix:

$$
(x_k,y_k)=\left(\frac{\sum_{0\le i<k}v_i}{V},\frac{\sum_{0\le i<k}m_i}{M}\right),\qquad 0\le k\le n.
$$

These are points at row boundaries, not fitted values at arbitrary volume fractions. A two-pass calculation first obtains the denominators; it then emits $(0,0)$ and one normalized pair after each row. Both coordinates are nondecreasing and end at $(1,1)$; a dry row repeats the previous point. A wet but sediment-free event has no normalized mass coordinate. Sorting by concentration instead of by time changes the question.

## Interpreting a point

For $x_k>0$, $y_k/x_k$ is the mean sediment concentration of the prefix divided by the mean for the whole record: expand each share and cancel the positive denominators. Thus a point above the diagonal means disproportionately much mass has passed by that prefix. It implies neither that every earlier sample was concentrated nor that a universal first-flush threshold has been met.

For the 5 m³, 0.26 kg example on the sampled-load page, the first row carries 2 m³ and 0.20 kg. Its point is $(2/5,10/13)$, and its mass-to-volume share ratio is $25/13$. Reversing the two rows leaves the event totals unchanged but gives first point $(3/5,3/13)$ instead.

As a field reading, Table 1 of the motorway study below reports that the first 30% of runoff volume carried 39.7% of total suspended solids (TSS) mass in event 1 and 19% in event 2. The corresponding share ratios are about 1.32 and 0.63. These are reported values of the study's mass–volume curves at a specified volume fraction, not necessarily row-boundary points of this discrete record. They do not reconstruct the samples or convert between TSS and suspended-sediment laboratory methods.

## Depends on

- [Sampled event load from a runoff record](sampled-event-sediment-load.md)

## Proof depends on

- [Sampled event load from a runoff record](sampled-event-sediment-load.md)

## Sources

- [*Metal distribution in first flush in highway runoff of one of the busiest motorway junctions in the UK*](https://doi.org/10.1039/D2EW00919F), *Environmental Science: Water Research & Technology* (2023), “Pollutant mass distribution vs. volume,” equation (1), Figures 4–5 and Table 1. The definition above uses the study's cumulative normalization on explicit interval masses and volumes, without assuming its interpolation model.
- [*Effect of Urban Stormwater Road Runoff of Different Land Use Types on an Urban River in Shenzhen, China*](https://doi.org/10.3390/w11122545), *Water* 11 (2019), 2545, §2.3, equations (1)–(2), for the ratio of mass share to volume share.
