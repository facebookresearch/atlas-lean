# Memory Force

The linearized memory acceleration integrates the displacements from each past cell
position $x_j(τ)$ to the current position $x_i(t)$, weighted by the negative kernel at lag
$t-τ$. The sum includes $j=i$. The integral runs from $0$ to $t$, with reversed orientation
for $t<0$ and value zero for a nonintegrable integrand.

## Sources

- [E. Di Costanzo et al., *A hybrid mathematical model of collective motion under alignment and chemotaxis* (§5, (5.15))](<https://arxiv.org/abs/1507.02980>) (not read; unverified).
