# Cumulative sediment mass versus cumulative runoff volume

Two storms can have the same total mass and volume yet carry their sediment at different times. A mass–volume curve compares the share of mass already discharged with the share of volume already discharged, in time order.

**Definition (normalized cumulative mass versus volume).** Use the observation model of Zakharova, Pouran and Wheatley, equation (1): discharge and concentration vary linearly between successive measurements. At one outlet, take the $N\ge1$ complete, chronological observations used in the sums. For interval $i$, the source uses duration $\Delta t_i>0$, discharge $Q_i\ge0$, concentration $C_i\ge0$, discharged volume $V_i=Q_i\Delta t_i$ and sampled mass $C_iV_i$, the summand of the [sampled event load](sampled-event-sediment-load.md). Use consistent units and assume positive total volume and positive total mass. At each observation index $1\le j\le N$, plot cumulative mass fraction against cumulative volume fraction, with horizontal and vertical coordinates respectively

$$
x_j=\frac{\sum_{i=1}^j Q_i\Delta t_i}{\sum_{i=1}^N Q_i\Delta t_i},\qquad
y_j=\frac{\sum_{i=1}^j C_iQ_i\Delta t_i}{\sum_{i=1}^N C_iQ_i\Delta t_i}.
$$

These are the sums printed in equation (1). The linear-between-measurements assumption is not a rule for choosing a left endpoint, right endpoint, or mean reading. In particular the printed product is not asserted to equal the exact integral of the product of two interpolated signals.

## Expansion: row-boundary points for a field record

The same normalization can be applied to an explicitly rectangular record, **without** adopting the study's interpolation model. Take the row volumes and mass estimates from the [sampled-load calculation](sampled-event-sediment-load.md), including its dry-row convention if needed. First accumulate the two totals. If either is zero, do not report a normalized pair. Otherwise emit $(0,0)$ for the empty prefix and, after each row, divide each running sum by its own total. For $N$ rows this gives $N+1$ boundary points. Nonnegative increments make each coordinate nondecreasing; the last point is $(1,1)$. A dry row repeats the previous point, while a wet row with zero sediment increases only the volume coordinate. The list does not specify an interpolation between its points.

The input convention matters. Suppose on a one-second interval that both discharge (m³/s) and concentration (kg/m³) rise linearly from 0 to 2 in their respective units. Taking each interval representative to be its time mean gives a rectangular mass estimate of $1\cdot1\cdot1=1$ kg. Integrating the product of the linear signals gives $\int_0^1 4t^2\,dt=4/3$ kg. This constructed example distinguishes two calculations; it is not a reconstruction of a study interval.

## Interpreting a point

For $x_j>0$, the ratio $y_j/x_j$ is the mean concentration of the prefix divided by the mean for the whole record, using the same mass and volume estimates in both means. A point above the diagonal therefore says that disproportionately much mass has already passed, not that every earlier reading was high.

For the 5 m³, 0.26 kg rectangular example on the sampled-load page, the first row carries 2 m³ and 0.20 kg. Its point is $(2/5,10/13)$, and its mass-to-volume share ratio is $25/13$. Reversing the two rows leaves the event totals unchanged but gives first point $(3/5,3/13)$ instead.

Table 1 of the motorway study reports that the first 30% of runoff volume carried 39.7% of total suspended solids (TSS) mass in event 1 and 19% in event 2. The corresponding share ratios are about 1.32 and 0.63. These are values of the study's curves at a specified volume fraction, not necessarily observations at interval boundaries. They do not supply the raw samples or a conversion between TSS and suspended-sediment laboratory methods.

## Depends on

- [Sampled event load from a runoff record](sampled-event-sediment-load.md)

## Proof depends on

- [Sampled event load from a runoff record](sampled-event-sediment-load.md)

## Sources

- Zakharova, Pouran and Wheatley, [*Metal distribution in first flush in highway runoff of one of the busiest motorway junctions in the UK*](https://doi.org/10.1039/D2EW00919F), *Environmental Science: Water Research & Technology* 9 (2023), 3290–3301, “Pollutant mass distribution vs. volume,” equation (1), for the between-measurement assumption and the normalized sums; Figures 4–5 for the ordering of points; Table 1 for the two TSS readings.
- [*Effect of Urban Stormwater Road Runoff of Different Land Use Types on an Urban River in Shenzhen, China*](https://doi.org/10.3390/w11122545), *Water* 11 (2019), 2545, §2.3, equations (1)–(2), for the sampled load and the ratio of mass share to volume share.
