# Period map for capped storage

Let $n$ be a positive integer. The capacity $C$, inflows $Q_i$
and demands $D_i$ for $0\le i<n$ are nonnegative real volumes in the same unit.
There is no evaporation or seepage. Add the inflow and withdraw the demand before
spilling any excess. For a real balance $s\le C$, put

$$
S_0(s)=s,\qquad S_{i+1}(s)=\min\{C,S_i(s)+Q_i-D_i\}\quad(0\le i<n).
$$

The period map $F(s)=S_n(s)$ acts on $(-\infty,C]$. Negative balances are allowed
here to describe shortfalls, not reset to zero. Let $A_n=\sum_{i=0}^{n-1}(D_i-Q_i)$
be net demand. Start the deficit at $K_0=0$ and set
$K_{i+1}=\max\{0,K_i+D_i-Q_i\}$ for $0\le i<n$. Write $U=C-K_n$.

Then $F(s)=\min\{s-A_n,U\}$, and its fixed points are exactly

$$
\{s\le C:F(s)=s\}=
\begin{cases}
\varnothing & A_n>0,\\
\{U\} & A_n<0,\\
(-\infty,U] & A_n=0.
\end{cases}
$$

This tests only the endpoint. A fixed point need not give nonnegative storage
throughout the period, and $U$ itself may be negative.

## Depends on

- [Net deficit over a window](../reservoir-storage-capacity-by-the-sequent-peak-m/suffix-deficit-sum.md) starting at step zero
- [Sequent-peak storage deficit](../reservoir-storage-capacity-by-the-sequent-peak-m/required-storage-at.md)
- [Fixed points of a self-map](../../../../Dynamics/topological-symbolic-dynamics/actions-orbits-and-limit-sets/fixed-points-of-a-self-map/the-points-left-unchanged.md)

## Proof depends on

- [Spill-capped storage from an arbitrary initial volume](storage-from-an-arbitrary-start.md) for starts in $[0,C]$
- [Nonnegativity of the storage deficit](../reservoir-storage-capacity-by-the-sequent-peak-m/required-storage-at-nonneg.md)

## Expansion

Distinguish the algebraic fixed points from the volumes that meet every demand.

## Sources

The fixed-point classification is derived here. The [full-start balance](../reservoir-storage-capacity-by-the-sequent-peak-m/storage-eq-capacity-sub-required-storage.md)
specifies the order of release and spill.
