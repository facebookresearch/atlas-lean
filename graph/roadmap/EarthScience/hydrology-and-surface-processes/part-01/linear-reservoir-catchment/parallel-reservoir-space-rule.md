# Space rule for parallel supply reservoirs

Onen (§2.2.4, p. 28) describes a coordination goal for parallel reservoirs that can
meet a common demand individually or together. The space rule seeks to equalise ratios:
for each reservoir, compare the space left when a chosen interval closes with the
inflow expected over the remainder of that refill season.

**Definition.** Consider $n$ such reservoirs, where $n$ is an integer with $n\ge 2$.
Fix an interval during refill. For each $i\in\{1,\ldots,n\}$, write $E_i\ge 0$ for the
unused capacity of reservoir $i$ at the close of the interval and $F_i$ for its predicted
inflow volume from then until the season ends. Use real volumes in a common unit.
For this definition take $F_i>0$ for every $i$. We write the **space-rule target** as

$$
\frac{E_i}{F_i}=\frac{E_j}{F_j}\qquad (1\le i,j\le n).
$$

## Depends on

None.

## Proof depends on

None.

## Sources

- M. O. Onen,
  [*Numerical simulation model of single and multiple reservoir operations: Concepts, Numerical modeling, operational rules, and operation optimization*](https://escholarship.org/content/qt97162656/qt97162656.pdf#page=40),
  MSc thesis, University of California, Irvine (2018), §2.2.4, p. 28, final paragraph
  on shared demands, before the separate discussion of side demands on p. 29.
