# Minimal-perturbation program for position auction prices

In the [quality-weighted position auction](quality-weighted-position-auction.md), observed prices $p_s = b_{s+1}e_{s+1} > 0$ need not satisfy the necessary condition of the [bounds on values](equilibrium-prices-bound-advertisers-values.md) that the incremental costs decrease. The *minimal-perturbation program* rescales each price by a multiplier $d_s$ (equivalently, each ad quality) as little as possible, in squared error, so that the condition holds:

$$\min_{d \in \mathbb{R}^S}\ \sum_{s=1}^{S} (d_s - 1)^2 \quad \text{subject to} \quad \frac{d_{s-1}p_{s-1}x_{s-1} - d_s p_s x_s}{x_{s-1} - x_s} \;\ge\; \frac{d_s p_s x_s - d_{s+1}p_{s+1}x_{s+1}}{x_s - x_{s+1}} \quad (2 \le s \le S),$$

with $x_{S+1} = 0$. The constraints are linear in $d$, so this is a quadratic program over a polyhedron, and $d = 0$ satisfies every constraint with equality. The deviations $|d_s - 1|$ measure how far observed prices are from those of a symmetric equilibrium.

## Depends on

- [Quality-weighted position auction](quality-weighted-position-auction.md)
- [Equilibrium prices bound advertisers' values](equilibrium-prices-bound-advertisers-values.md)

## Proof depends on

None.

## Sources

- Hal R. Varian, "Position Auctions", International Journal of Industrial Organization 25(6) (2007), 1163–1178, doi:10.1016/j.ijindorg.2006.10.002 (available online 16 November 2006), Section 10, the quadratic programming problem and the mean absolute deviation, pp. 1174–1175.
