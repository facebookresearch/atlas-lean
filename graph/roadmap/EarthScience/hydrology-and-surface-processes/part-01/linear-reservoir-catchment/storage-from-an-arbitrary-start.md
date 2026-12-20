# Spill-capped storage from an arbitrary initial volume

Let $n$ be a positive integer. For each step $0\le i<n$, let $Q_i$ and $D_i$ be
the inflow and demand. These inputs and the reservoir capacity $C$ are nonnegative
real volumes in the same unit. Let $s\in[0,C]$ be the initial volume.
With no evaporation or seepage, withdraw the demand before spilling any excess:

$$
S_0(s)=s,\qquad S_{i+1}(s)=\min\{C,S_i(s)+Q_i-D_i\}.
$$

A negative balance records a shortfall; the recurrence does not reset it to zero.
Write $A_t=\sum_{i=0}^{t-1}(D_i-Q_i)$ for the cumulative net demand, with $A_0=0$.
Independently of $s$, compute the [storage deficit](../reservoir-storage-capacity-by-the-sequent-peak-m/required-storage-at.md)
from $K_0=0$ by $K_{i+1}=\max\{0,K_i+D_i-Q_i\}$.

**Theorem.** At every integer time $0\le t\le n$, the balance is the smaller of
what would remain without spill and what would remain from a full start:

$$
S_t(s)=\min\{s-A_t,\ C-K_t\}.
$$

## Depends on

- [Net deficit over a window ending at the observation time](../reservoir-storage-capacity-by-the-sequent-peak-m/suffix-deficit-sum.md)
- [Sequent-peak storage deficit](../reservoir-storage-capacity-by-the-sequent-peak-m/required-storage-at.md)

## Proof depends on

- [Storage identity for a full start](../reservoir-storage-capacity-by-the-sequent-peak-m/storage-eq-capacity-sub-required-storage.md)

## Expansion

Keep the starting volume free in the storage identity, including an empty or full
reservoir, and cover the entire record even when a demand cannot be met.

## Sources

- The arbitrary-start identity is derived here. The spill convention is that of
  `EarthScience.storage_eq_capacity_sub_requiredStorageAt` in
  `PhyslibExt.EarthScience.StorageCapacity`; the net and reflected deficits are
  `EarthScience.suffixDeficitSum` (starting at zero) and `EarthScience.requiredStorageAt`
  in `PhyslibExt.EarthScience.StorageDeficitWalk`.
- Background on initial storage, water balance and spill: M. O. Onen,
  [*Numerical simulation model of single and multiple reservoir operations: Concepts, Numerical modeling, operational rules, and operation optimization*](https://escholarship.org/content/qt97162656/qt97162656.pdf#page=26),
  MSc thesis, University of California, Irvine (2018), §2.2.1, pp. 14–17, equations
  (2.2), (2.3) and (2.5) (not read; unverified).
