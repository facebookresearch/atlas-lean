# Coordinated discharge from Jackson Lake and Palisades

**Definition.** In the flood simulation of Rougé and coauthors for 2011, the two reservoirs
operate under a joint rule starting in March's final week. The model allows one day for
water from Jackson Lake to reach Palisades.

Let $j,p\in[0,1]$ be the fractions of capacity occupied at Jackson Lake and Palisades,
respectively, when the decision is made. The policy prescribes the pair of discharges
$(Q_J,Q_P)$, in that order and in cubic metres per second, by

$$
Q_J=\begin{cases}
200 & \text{if }p<0.40\text{ or }j>0.98,\\
50 & \text{otherwise},
\end{cases}
\qquad Q_P=682-100.
$$

Here $682$ is the historical daily maximum at Palisades used as a reference for the policy.

## Depends on

None.

## Proof depends on

None.

## Sources

- C. Rougé, P. M. Reed, D. S. Grogan, S. Zuidema, A. Prusevich, S. Glidden,
  J. R. Lamontagne and R. B. Lammers,
  [*Coordination and control – limits in standard representations of multi-reservoir operations in hydrological modeling*](https://hess.copernicus.org/articles/25/1365/2021/hess-25-1365-2021.pdf#page=16),
  *Hydrology and Earth System Sciences* 25 (2021), §4.5.1, p. 1380, the two discharge
  thresholds, the Palisades target and the routing delay.
