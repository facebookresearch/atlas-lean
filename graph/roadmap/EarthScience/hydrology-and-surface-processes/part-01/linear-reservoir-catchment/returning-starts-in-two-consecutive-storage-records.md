# Returning starts in two consecutive storage records

A period has $n\ge 1$ steps. The capacity $C$, inflows $Q_i$ and demands $D_i$
for $0\le i<n$ are nonnegative real volumes in a common unit. There is no
evaporation or seepage. At each step add the inflow, withdraw the demand and
then spill any excess. A negative balance records a shortfall, not an empty
reservoir. For $s\in[0,C]$, put

$$
S_0(s)=s,\qquad S_{i+1}(s)=\min\{C,S_i(s)+Q_i-D_i\}\quad(0\le i<n).
$$

A **returning start** is a volume $s$ with $S_n(s)=s$ and $S_t(s)\in[0,C]$
at every integer time $0\le t\le n$.

Run the deficit calculation over two copies of the period without resetting it
at the join. Define

$$
K_0=0,\qquad K_{j+1}=\max\{0,K_j+D_{j\bmod n}-Q_{j\bmod n}\}\quad(0\le j<2n),
$$

$$
W_2=\max_{0\le j\le 2n}K_j,\qquad U=C-K_n,\qquad
A_t=\sum_{i=0}^{t-1}(D_i-Q_i)\quad(0\le t\le n).
$$

A returning start exists if and only if $C\ge W_2$ and $A_n\le 0$, that is,
capacity covers the two-cycle requirement and total inflow meets total demand.
Under these conditions, the volume $U$ left after the first period from a full
start satisfies

$$
S_t(U)=C-K_{n+t}\in[0,C]\quad(0\le t\le n),\qquad S_n(U)=U.
$$

For $C\ge W_2$, the set of returning starts is $\{U\}$ under strict surplus
($A_n<0$) and the closed interval $[L,U]$ under equal totals ($A_n=0$),
where $L=\max_{0\le t\le n}A_t$.
This maximum includes the empty sum $A_0=0$. The endpoints may coincide.

## Depends on

- [Active storage capacity for two copies of a flow record](two-cycle-active-storage.md)
- [Sequent-peak storage deficit](../reservoir-storage-capacity-by-the-sequent-peak-m/required-storage-at.md) on the doubled record
- [Net deficit over a window](../reservoir-storage-capacity-by-the-sequent-peak-m/suffix-deficit-sum.md) starting at step zero
- [Maximum of a nonempty finite set](../../../../SetTheory/finite-sets/bounds-and-extrema-of-finite-sets/max.md)

## Proof depends on

- [Closed form of the period map for capped storage](period-map-capped-storage-formula.md)
- [Fixed points of the period map for capped storage](period-map-capped-storage-fixed-points.md)
- [Spill-capped storage from an arbitrary initial volume](storage-from-an-arbitrary-start.md)
- [Storage identity for a full start](../reservoir-storage-capacity-by-the-sequent-peak-m/storage-eq-capacity-sub-required-storage.md)
- [Feasibility from a full start](../reservoir-storage-capacity-by-the-sequent-peak-m/storage-feasible-iff.md)
- [The worst required storage is the largest storage deficit](../reservoir-storage-capacity-by-the-sequent-peak-m/required-storage-at-le-worst-and-exists.md)
- [Nonnegativity of the storage deficit](../reservoir-storage-capacity-by-the-sequent-peak-m/required-storage-at-nonneg.md)

## Expansion

Check feasibility across the join and include both endpoints when describing
all the starts for balanced totals.

## Sources

- The return criterion, profile and set of starting volumes are derived here.
  The [two-cycle sizing definition](two-cycle-active-storage.md) specifies the
  repeated record. The spill convention is that of
  `EarthScience.storage_eq_capacity_sub_requiredStorageAt` in
  `PhyslibExt.EarthScience.StorageCapacity`.
- Background on sizing from a repeated record only: P. C. Yannopoulos and
  A. C. Demetracopoulos,
  [*A Novel Methodology for Multiple-Year Regulation of Reservoir Active Storage Capacity*](https://www.mdpi.com/2073-4441/10/9/1254),
  *Water* 10 (2018), article 1254, §2, equation (5) and Tables 1–3 (not read; unverified).
