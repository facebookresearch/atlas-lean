# Level-pool (modified Puls) routing

The modified Puls method advances the stage one time step using adjacent inflows and the previous stage. It returns no full trace if an input step lies outside the rating curve.

**Definition.** Let a level pool on $[h_0,h_1]$ and a routing interval $\Delta t>0$ have [storage-indication function](storage-indication-function.md) $N$, with working range $[0,N(h_1)]$ and [inverse reading](storage-indication-inversion.md) $N^{-1}$. Take a number of steps $n\in\mathbb{N}$, nonnegative inflow ordinates $I_0,\dots,I_n$ (volumes per unit time) at the times $t_0+j\,\Delta t$, and an initial stage $H_0\in[h_0,h_1]$. The **level-pool routing** of $I$ from $H_0$ is the sequence of stages $H_0,H_1,\dots,H_n$ given for $0\le j<n$ by

$$
N_{j+1}=\frac{I_j+I_{j+1}}{2}+\bigl(N(H_j)-O(H_j)\bigr),\qquad H_{j+1}=N^{-1}(N_{j+1}),
$$

where step $j$ is defined only when $0\le N_{j+1}\le N(h_1)$. Process the steps in increasing index order. Stop at the first out-of-range value; do not clamp it to a table endpoint or extrapolate. The routing exists when all $n$ steps are defined; its routed outflows and storages are $O_j=O(H_j)$ and $S_j=S(H_j)$ for $0\le j\le n$. For $n=0$ the routing is $H_0$ alone. The bracket equals $S(H_j)/\Delta t-O(H_j)/2$: each step subtracts the outflow at its start once, and the outflow $O_{j+1}$ it produces enters only through $N_{j+1}$. The initial outflow $O_0=O(H_0)$ is fixed by $H_0$, and is $0$ when the pool starts at $h_0$.

## One row of the published working table

In *National Engineering Handbook* Example 17–1, Table 17–6, the 0.5 h row has indication 625 and outflow 290 ft³/s. The next two inflows are 1,250 and 2,500 ft³/s. Their mean is 1,875 ft³/s, so the next indication is $1875+625-290=2210$ ft³/s. The table reports outflow 1,016 ft³/s. This tests the recurrence against the published row, not a claim about which interpolation rule reproduces every rounded table value.

## Worked example

These are idealized teaching numbers. A prismatic pool has plan area 3,600 m² and stages $0\le h\le 2$ m, so $S(h)=3600\,h$ m³. Its outflow is $O(h)=0$ m³/s for $h\le 0.5$ m and $O(h)=2(h-0.5)$ m³/s above, an idealized linear rating rather than a weir law. With $\Delta t=3600$ s, $S/\Delta t=h$, so $N(h)=h$ for $h\le 0.5$ and $N(h)=2h-0.5$ above; the working range is $[0,3.5]$ m³/s. The inverse reading is $N^{-1}(v)=v$ for $v\le 0.5$ and $(v+0.5)/2$ above, with outflow $0$ or $v-0.5$.

Route hourly inflows $0,1,3,2,1,0$ m³/s from an empty pool, $H_0=0$:

| $j$ | $I_j$ (m³/s) | $(I_{j-1}+I_j)/2$ | $N_j$ (m³/s) | $H_j$ (m) | $O_j$ (m³/s) | $S_j$ (m³) |
|---|---|---|---|---|---|---|
| 0 | 0 | | 0 | 0 | 0 | 0 |
| 1 | 1 | 0.5 | 0.5 | 0.5 | 0 | 1,800 |
| 2 | 3 | 2 | 2.5 | 1.5 | 2 | 5,400 |
| 3 | 2 | 2.5 | 3 | 1.75 | 2.5 | 6,300 |
| 4 | 1 | 1.5 | 2 | 1.25 | 1.5 | 4,500 |
| 5 | 0 | 0.5 | 1 | 0.75 | 0.5 | 2,700 |

For instance $N_3=2.5+(2.5-2)=3$. The peak outflow, 2.5 m³/s, comes one hour after the inflow peak and is smaller than it. Stages between 0 and 0.5 m all have outflow 0 but distinct values of $N$, so the reading stays unique. With inflows $0,2,5,\dots$ instead, $N_1=1$ gives $H_1=0.75$ m and $O_1=0.5$ m³/s, and then $N_2=3.5+(1-0.5)=4$ exceeds the working range: the second step is undefined, because the pool's data do not reach the stage that inflow would need.

## Effect of the time step

The one-hour example has a special cancellation: above the outlet crest, $S/\Delta t-O/2=h-(h-0.5)=0.5$. Once both stages are above the crest, the next outflow equals the mean of the two inflows; the apparent lag here is not a general property of a level pool. To see the effect of starting storage, keep the same pool and shorten the step to 1,800 s. Above the crest $N(h)=3h-0.5$ and $N(h)-O(h)=h+0.5$. With both endpoint inflows equal to 1 m³/s, starting at 0.75 m gives a next stage of $11/12$ m and outflow $5/6$ m³/s; starting at 1.25 m instead gives $13/12$ m and $7/6$ m³/s.

## Depends on

- [Storage-indication function of a level pool](storage-indication-function.md)
- [Reading the outflow from a storage-indication value](storage-indication-inversion.md)

## Proof depends on

- [Reading the outflow from a storage-indication value](storage-indication-inversion.md)

## Sources

- USDA Natural Resources Conservation Service, [*National Engineering Handbook*, Part 630 Hydrology, Chapter 17 “Flood Routing”](https://directives.nrcs.usda.gov//sites/default/files2/1720461124/Chapter%2017%20-%20Flood%20Routing.pdf) (210–VI–NEH, Amendment 69, April 2014): §630.1702(f), p. 17–10, equation 17–3, $\frac{I_1+I_2}{2}+\left(\frac{S_1}{\Delta t}-\frac{O_1}{2}\right)=\frac{S_2}{\Delta t}+\frac{O_2}{2}$; Example 17–1, step 7, p. 17–14, and Table 17–6, p. 17–17, which starts from zero inflow, storage and outflow and forms each row as average inflow plus the previous $S_2/\Delta t+O_2/2$ minus the previous outflow.
- Federal Highway Administration, [*Urban Drainage Design Manual*](https://www.fhwa.dot.gov/engineering/hydraulics/Pubs/10009/10009.Pdf), Hydraulic Engineering Circular No. 22, 3rd edition, FHWA-NHI-10-009 (September 2009, revised August 2013), §8.5, equation 8-30, p. 8-39, and Step 6, pp. 8-41 to 8-42: columns (3) + (4) − (5), with the ending values of one interval carried as the beginning values of the next, and initial values generally taken as zero.
