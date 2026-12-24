# Reservoir water balance with precipitation and evaporation

**Definition.** Consider one interval of length $\Delta t>0$. At its start and end, indexed
by $j=0,1$ respectively, write $S_j$ for stored volume, $I_j$ for the total inflow rate
excluding direct precipitation and $Q_j$ for discharge from the reservoir. Let $P_j$ be
the rate at which precipitation adds water directly to the pool and $E_j$ the rate at
which evaporation removes it. The storages are real volumes. All four rates are volumetric,
using the volume unit of $S_j$ per time unit of $\Delta t$.

The **reservoir balance constraint** in the model of Yassin and coauthors is

$$
\frac{S_1-S_0}{\Delta t}
=\frac{I_1+I_0}{2}-\frac{Q_1+Q_0}{2}
 +\frac{P_1+P_0}{2}-\frac{E_1+E_0}{2}.
$$

## Remarks

The source's claims beyond the statement above. The model pairs this constraint with a separate
rule for discharge: $S_1$ and $Q_1$ are both unknowns in the step (§3, p. 3740, equation (1)
and the paragraph immediately before it) (not read; unverified).

## Sources

- F. Yassin, S. Razavi, M. Elshamy, B. Davison, G. Sapriza-Azuri and H. Wheater,
  [*Representation and improved parameterization of reservoir operation in hydrological and land-surface models*](https://hess.copernicus.org/articles/23/3735/2019/hess-23-3735-2019.pdf#page=6),
  *Hydrology and Earth System Sciences* 23 (2019), §3, p. 3740, equation (1) and the
  paragraph immediately before it.
