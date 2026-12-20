# Initial volumes for periodic reservoir storage

Consider a period of $n$ steps, where $n$ is a positive integer. The capacity $C$,
inflows $Q_i$ and demands $D_i$ for $0\le i<n$ are nonnegative real volumes in one
unit. There is no evaporation or seepage. Starting at $s\in[0,C]$, withdraw each
demand before spilling the excess:

$$
S_0(s)=s,\qquad S_{i+1}(s)=\min\{C,S_i(s)+Q_i-D_i\}\qquad(0\le i<n).
$$

Call $s$ a **returning start** if $0\le S_t(s)\le C$ for every integer $0\le t\le n$
and $S_n(s)=s$.

**Sizing.** On two consecutive copies of the record, compute the
[storage deficit](../reservoir-storage-capacity-by-the-sequent-peak-m/required-storage-at.md)
without resetting it at the join. Write $W_2$ for the
[two-cycle active storage capacity](two-cycle-active-storage.md):

$$
K_0=0,\qquad K_{j+1}=\max\{0,K_j+D_{j\bmod n}-Q_{j\bmod n}\}
\quad(0\le j<2n),\qquad W_2=\max_{0\le j\le 2n}K_j.
$$

**Theorem.** A returning start exists exactly when

$$
C\ge W_2\qquad\text{and}\qquad \sum_{i=0}^{n-1}Q_i\ge\sum_{i=0}^{n-1}D_i.
$$

Under these conditions, take the volume left halfway through the doubled record
from a full start, $U=C-K_n$. It satisfies

$$
S_t(U)=C-K_{n+t}\in[0,C]\quad(0\le t\le n),\qquad S_n(U)=U.
$$

For $C\ge W_2$, a strict surplus of inflow over demand makes $U$ the unique
returning start. When the totals agree, the returning starts at such a capacity
are exactly the volumes in the closed interval $[L,U]$, where

$$
L=\max_{0\le t\le n}\sum_{i=0}^{t-1}(D_i-Q_i).
$$

The empty sum at $t=0$ is zero. The interval may consist of a single volume.

## Depends on

- [Two-cycle active storage capacity](two-cycle-active-storage.md)
- [Sequent-peak storage deficit](../reservoir-storage-capacity-by-the-sequent-peak-m/required-storage-at.md)
- [Net deficit over a window ending at the observation time](../reservoir-storage-capacity-by-the-sequent-peak-m/suffix-deficit-sum.md)

## Proof depends on

- [Spill-capped storage from an arbitrary initial volume](storage-from-an-arbitrary-start.md)
- [Storage identity for a full start](../reservoir-storage-capacity-by-the-sequent-peak-m/storage-eq-capacity-sub-required-storage.md)
- [Feasibility from a full start](../reservoir-storage-capacity-by-the-sequent-peak-m/storage-feasible-iff.md)
- [The worst required storage is the largest storage deficit](../reservoir-storage-capacity-by-the-sequent-peak-m/required-storage-at-le-worst-and-exists.md)
- [Nonnegativity of the storage deficit](../reservoir-storage-capacity-by-the-sequent-peak-m/required-storage-at-nonneg.md)

## Expansion

Separate the fixed points of the one-period storage map from the check that the
whole trajectory stays in bounds. Include the join between copies in the trajectory
and distinguish strict surplus from equal totals in the fixed-point condition.

## Sources

- The criterion, storage profile and set of returning starts are derived here.
  The [two-cycle sizing definition](two-cycle-active-storage.md) specifies the
  repeated record. The spill convention is that of
  `EarthScience.storage_eq_capacity_sub_requiredStorageAt` in
  `PhyslibExt.EarthScience.StorageCapacity`.
- Background on sizing from a repeated record only: P. C. Yannopoulos and
  A. C. Demetracopoulos,
  [*A Novel Methodology for Multiple-Year Regulation of Reservoir Active Storage Capacity*](https://www.mdpi.com/2073-4441/10/9/1254),
  *Water* 10 (2018), article 1254, §2, equation (5) and Tables 1–3 (not read; unverified).
