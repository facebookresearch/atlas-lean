# Active storage capacity for two copies of a flow record

**Definition.** Let $n$ be a positive integer. A regulation period consists of $n$ intervals.
For each integer $0\le i<n$, let $Q_i$ and $D_i$ be the inflow and demand volumes in interval $i$,
nonnegative real numbers in a common unit. To size the reservoir, put a second copy of the
period immediately after the first. Write $Q^{(2)}$ and $D^{(2)}$ for these records, so that

$$
Q^{(2)}_i=Q^{(2)}_{n+i}=Q_i,\qquad D^{(2)}_i=D^{(2)}_{n+i}=D_i
\qquad (0\le i<n).
$$

The **two-cycle active storage capacity** of Yannopoulos and Demetracopoulos is the
[worst required storage](../reservoir-storage-capacity-by-the-sequent-peak-m/worst-required-storage.md)
for inflows $Q^{(2)}$ and demands $D^{(2)}$ over all $2n$ intervals. Start the
[storage deficit](../reservoir-storage-capacity-by-the-sequent-peak-m/required-storage-at.md)
at zero and carry it across the join without resetting it.

## Remarks

The source's claims beyond the statement above. Two copies always give a sizing value
for the finite horizon of $2n$ intervals (§2, procedure (a)–(e) and Tables 1–3). For
further repetitions of the same loss-free record, the authors give
$\sum_{i=0}^{n-1} Q_i\ge\sum_{i=0}^{n-1}D_i$ as a sufficient condition for that capacity
to remain adequate. If demand over one period exceeds its inflow, the required capacity
keeps growing as more copies are added (§2, equation (5) and the discussion of Table 3).

## Depends on

- [Worst required storage over the horizon](../reservoir-storage-capacity-by-the-sequent-peak-m/worst-required-storage.md)
- [Sequent-peak storage deficit after t steps](../reservoir-storage-capacity-by-the-sequent-peak-m/required-storage-at.md)

## Proof depends on

None.

## Sources

- P. C. Yannopoulos and A. C. Demetracopoulos,
  [*A Novel Methodology for Multiple-Year Regulation of Reservoir Active Storage Capacity*](https://www.mdpi.com/2073-4441/10/9/1254),
  *Water* 10 (2018), article 1254, §2, equations (1)–(3) and (5), the zero-height dam
  procedure (a)–(e) and Tables 1–3.
