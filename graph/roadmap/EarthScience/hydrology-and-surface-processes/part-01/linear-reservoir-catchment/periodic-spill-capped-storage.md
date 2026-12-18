# Periodic storage in a spill-capped reservoir

Consider the inflows and demands of the [two-cycle sizing problem](two-cycle-active-storage.md).
One period has $n$ steps, with $n$ a positive integer. Write $Q_i$ and $D_i$ for the
nonnegative inflow and demand volumes at step $i$, for $0\le i<n$. Use the step of the
[spill-capped model](../reservoir-storage-capacity-by-the-sequent-peak-m/storage-eq-capacity-sub-required-storage.md),
but allow the initial volume $S_0$ to vary in $[0,C]$, where $C\ge 0$ is capacity.
With no evaporation or seepage, the storage after withdrawal and spill is

$$
S_{i+1}=\min\{C,S_i+Q_i-D_i\}\qquad (0\le i<n).
$$

Which conditions on the record and capacity suffice to choose $S_0$ so that
$S_i\ge 0$ throughout the period and $S_n=S_0$? The starting volume is part of the
question, not prescribed to be $C$.

## Depends on

- [Active storage capacity for two copies of a flow record](two-cycle-active-storage.md)
- [Spill-capped storage from a full start](../reservoir-storage-capacity-by-the-sequent-peak-m/storage-eq-capacity-sub-required-storage.md)

## Proof depends on

None.

## Expansion

Separate the capacity needed to meet demand on the doubled record from the choice of a
starting volume that returns after one period. Give a sourced or formally proved sufficient
condition for the return, specifying the initial volume and checking every intermediate
storage. Treat equal total inflow and demand explicitly.

## Sources

- P. C. Yannopoulos and A. C. Demetracopoulos,
  [*A Novel Methodology for Multiple-Year Regulation of Reservoir Active Storage Capacity*](https://www.mdpi.com/2073-4441/10/9/1254),
  *Water* 10 (2018), article 1254, §2, equation (5) and Tables 1–3, for sizing from
  a repeated record, not a periodicity theorem.
- M. O. Onen,
  [*Numerical simulation model of single and multiple reservoir operations: Concepts, Numerical modeling, operational rules, and operation optimization*](https://escholarship.org/content/qt97162656/qt97162656.pdf#page=26),
  MSc thesis, University of California, Irvine (2018), §2.2.1, pp. 14–17, equations
  (2.2), (2.3) and (2.5), for the initial volume, water balance and spill convention.
