# Level-pool routing is the trapezoidal continuity equation

A routed trace can be checked one step at a time without replaying a numerical inversion. Compare the change in stored volume with the trapezoidal inflow volume minus the trapezoidal outflow volume.

**Lemma.** Let a level pool on $[h_0,h_1]$, a routing interval $\Delta t>0$, inflow ordinates $I_0,\dots,I_n$ and an initial stage $H_0$ be as in [level-pool routing](level-pool-routing.md), with stage–storage function $S$ and stage–outflow function $O$ as in the [storage-indication function](storage-indication-function.md). A sequence of stages $H_0,\dots,H_n$ in $[h_0,h_1]$ starting at the given $H_0$ is the level-pool routing of $I$ from $H_0$ if and only if every step $0\le j<n$ satisfies the trapezoidal continuity equation

$$
S(H_{j+1})-S(H_j)=\frac{\Delta t}{2}\,(I_j+I_{j+1})-\frac{\Delta t}{2}\,\bigl(O(H_j)+O(H_{j+1})\bigr).
$$

## Why the step check is sufficient

Rearrange the displayed equation and divide by the positive step length. It says that the indication of the proposed next stage equals the value requested by the recurrence. A proposed stage in the permitted interval witnesses that the requested value is in range, and the inverse is unique. Starting at the prescribed initial stage gives the same trace by induction; the forward implication reverses the rearrangement.

**Accumulated balance (consequence).** Summing the step equations cancels the intermediate storages, just as in the [finite stock-flow identity](../../../../Economics/national-accounts-money-and-prices/stock-flow-identity/stock-eq-initial-add-flows.md). Thus a routing that exists over $n$ steps satisfies

$$
S(H_n)-S(H_0)=\Delta t\sum_{j=0}^{n-1}\frac{I_j+I_{j+1}}{2}-\Delta t\sum_{j=0}^{n-1}\frac{O(H_j)+O(H_{j+1})}{2}.
$$

For $n\ge 1$ the ordinates $I_0$, $I_n$, $O(H_0)$ and $O(H_n)$ enter it with weight $\Delta t/2$ and every other ordinate with weight $\Delta t$; for $n=0$ both sides are $0$.

## Worked example

In the [worked example](level-pool-routing.md) the inflow volume is $3600\,(0.5+2+2.5+1.5+0.5)=25{,}200$ m³, the outflow volume is $3600\,(0+1+2.25+2+1)=22{,}500$ m³, and the storage rises from 0 to 2,700 m³, the difference. Each of the five steps satisfies the continuity equation exactly. A recurrence that subtracted one and a half times the starting outflow would give stages $0,\ 0.5,\ 1.5,\ 1.25,\ 0.875,\ 0.5625$ m, which fail the equation at the last three steps by $-3{,}600$, $-2{,}700$ and $-1{,}350$ m³. One that did not subtract the starting outflow would reach $N_3=5$, outside the working range $[0,3.5]$. Starting instead at $H_0=0.75$ m, where $O(H_0)=0.5$ m³/s and $N(H_0)=1$ m³/s, the same inflows give outflows $0.5,\ 0.5,\ 2,\ 2.5,\ 1.5,\ 0.5$ m³/s; the inflow and outflow volumes are both 25,200 m³ and the final storage equals the initial one.

## Depends on

- [Level-pool (modified Puls) routing](level-pool-routing.md)
- [Storage-indication function of a level pool](storage-indication-function.md)

## Proof depends on

- [Level-pool routing](level-pool-routing.md)
- [Storage-indication function of a level pool](storage-indication-function.md)
- [Finite stock-flow identity](../../../../Economics/national-accounts-money-and-prices/stock-flow-identity/stock-eq-initial-add-flows.md)
- [Reading the outflow from a storage-indication value](storage-indication-inversion.md)
- [Sum over the empty range](../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum-range-zero.md)
- [Last term of a sum over a range](../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum-range-succ.md)

## Sources

- USDA Natural Resources Conservation Service, [*National Engineering Handbook*, Part 630 Hydrology, Chapter 17 “Flood Routing”](https://directives.nrcs.usda.gov//sites/default/files2/1720461124/Chapter%2017%20-%20Flood%20Routing.pdf) (210–VI–NEH, Amendment 69, April 2014): §630.1702(f), p. 17–9, the continuity equation for a given time interval (equation 17–1) and its expansion with average inflow and outflow, $\frac{\Delta t}{2}(I_1+I_2)-\frac{\Delta t}{2}(O_1+O_2)=S_2-S_1$ (equation 17–2); p. 17–10, "The storage-indication method uses equation 17–2 in the form" of equation 17–3.
- Federal Highway Administration, [*Urban Drainage Design Manual*](https://www.fhwa.dot.gov/engineering/hydraulics/Pubs/10009/10009.Pdf), Hydraulic Engineering Circular No. 22, 3rd edition, FHWA-NHI-10-009 (September 2009, revised August 2013), §8.5, equation 8-29, p. 8-37, and its rearrangement, equation 8-30, p. 8-39.
- Federal Highway Administration, *Urban Drainage Design*, Hydraulic Engineering Circular No. 22, 4th edition, FHWA-HIF-24-006 (February 2024), §10.5, equation 10.45, p. 226: the discretized continuity equation of the storage-indication or modified Puls method.
