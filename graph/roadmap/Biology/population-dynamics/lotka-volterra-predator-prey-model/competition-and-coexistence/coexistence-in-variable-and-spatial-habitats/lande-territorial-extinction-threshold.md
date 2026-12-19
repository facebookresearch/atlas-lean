# Lande's extinction threshold for territorial populations in fragmented habitat

In a territory-occupancy model where juveniles search a limited number of sites, the population persists exactly when the suitable habitat fraction exceeds an extinction threshold set by search ability and lifetime reproduction.

Let a fraction $h \in (0, 1]$ of territories be suitable, each occupied by at most one breeding female, and let each female holding a suitable territory produce on average $R_0 > 1$ female juveniles in her lifetime. Each juvenile examines up to $m \ge 1$ territories, chosen independently and uniformly at random (with replacement), and settles in the first suitable unoccupied one; at occupancy $p$ of suitable territories each examined territory is acceptable with probability $h(1 - p)$, independently. Define the demographic potential $k = (1 - 1/R_0)^{1/m} \in (0, 1)$.

**Theorem (Lande, 1987).** A positive equilibrium $p \in (0, 1]$ requires $R_0\bigl[1 - (1 - h(1 - p))^m\bigr] = 1$. If $h > 1 - k$ this has the unique solution

$$
p^* = 1 - \frac{1 - k}{h} \in (0, 1),
$$

the positive equilibrium occupancy; if $h \le 1 - k$ there is no positive equilibrium and the population goes extinct ($p = 0$ is the only equilibrium state). Occupancy therefore collapses to zero at a finite habitat loss $1 - h = k$, even though suitable habitat remains.

## Depends on

None.

## Proof depends on

- [Banach's fixed-point theorem](../../../../../Analysis/fixed-point-theory/banach-contraction-principle/fixed-point-is-fixed-pt.md)
- [Implicit function theorem](../../../../../Analysis/real-functions/multivariable-calculus/implicit-function-theorem.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. The territory-occupancy model with limited independent juvenile search.
2. Equilibrium balance between lifetime reproduction and settlement success.
3. The extinction threshold h = 1 - k and its dependence on R_0 and m.

## Sources

- [R. Lande, *Extinction thresholds in demographic models of territorial populations*, Amer. Nat. 130 (1987), 624-635](https://doi.org/10.1086/284734)
