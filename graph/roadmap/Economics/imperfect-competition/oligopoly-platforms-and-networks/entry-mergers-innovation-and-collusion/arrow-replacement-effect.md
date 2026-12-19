# Arrow replacement effect

For a cost-reducing process innovation, a firm in a competitive industry gains more from inventing than a monopolist that already earns rents with the old technology, and both private gains fall short of the social value of the invention under marginal-cost pricing.

**Setting.** Demand $D$ is continuous, differentiable with $D'<0$ where positive. The old unit cost is $\bar c$ with $D(\bar c)>0$; the innovation lowers it to $c\in(0,\bar c)$. For cost $x$, monopoly profit $\pi^m(x)=\max_p(p-x)D(p)$ has a unique interior maximizer $p^m(x)$. The innovation is drastic if $p^m(c)<\bar c$.

**Theorem (Arrow 1962).** Let $V^m=\pi^m(c)-\pi^m(\bar c)$ be the monopolist's gain. Let $V^c$ be the gain of an inventor in an industry pricing at $\bar c$: $V^c=(\bar c-c)D(\bar c)$ if non-drastic and $V^c=\pi^m(c)$ if drastic. Let $V^s=\int_c^{\bar c}D(p)\,dp$. Then

$$
V^m<V^c<V^s .
$$

## Depends on

None.

## Proof depends on

None.

## Proof

Since $p^m(c)$ is feasible at cost $\bar c$ but not optimal there (the first-order conditions differ because $D'<0$), $\pi^m(\bar c)>(p^m(c)-\bar c)D(p^m(c))$, so $V^m<(\bar c-c)D(p^m(c))$. In the non-drastic case $p^m(c)\ge\bar c$, so this is at most $V^c$; in the drastic case $V^m<\pi^m(c)=V^c$ because $\pi^m(\bar c)>0$. For the upper bound, $D$ is strictly decreasing on $[c,\bar c]$, so $(\bar c-c)D(\bar c)<V^s$; and if drastic, $\pi^m(c)\le\int_c^{p^m(c)}D(p)\,dp<V^s$.

## Sources

- Kenneth J. Arrow, Economic welfare and the allocation of resources for invention, in The Rate and Direction of Inventive Activity (Princeton University Press, 1962), 609-626: [doi:10.1515/9781400879762-024](https://doi.org/10.1515/9781400879762-024)
