# Space rule for parallel supply reservoirs

**Definition.** Consider $n\ge 2$ reservoirs in parallel supplying a shared demand:
water for that demand can come from one reservoir or a combination of them. Fix a
planning interval during the refill season. For each $i\in\{1,\ldots,n\}$ let

- $E_i\ge 0$ be the unused capacity of reservoir $i$ when the interval ends;
- $F_i>0$ be the inflow volume forecast for that reservoir from then until the season ends.

Both quantities are real volumes in a common unit. The **space rule** aims to leave the
same ratio of unused capacity to forecast inflow at every reservoir. Its target is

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
