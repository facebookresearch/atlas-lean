# Pastor-Satorras–Vespignani immunization thresholds on scale-free networks

In the heterogeneous mean-field SIS model the epidemic threshold is $\lambda_c=\langle k\rangle/\langle k^2\rangle$, so on scale-free networks uniform random immunization needs coverage tending to one, whereas immunizing all nodes above a degree cutoff restores a finite threshold.

Let the heterogeneous mean-field SIS model on an uncorrelated network with degree distribution $P(k)$, $k\ge m\ge 1$, finite mean $\langle k\rangle$ and second moment $\langle k^2\rangle$, have spreading rate $\lambda>0$ and recovery rate one, so an endemic state exists if and only if $\lambda>\lambda_c=\langle k\rangle/\langle k^2\rangle$. Uniform immunization makes each node immune independently with probability $g\in[0,1)$. Targeted immunization makes immune all nodes of degree greater than $k_t$; immune nodes keep their edges but never become infected, so the mean-field equation for a node of degree $k\le k_t$ is $\dot\rho_k=-\rho_k+\lambda k(1-\rho_k)\Theta$ with $\Theta=\sum_{k'\le k_t}k'P(k')\rho_{k'}/\langle k\rangle$.

**Theorem (Pastor-Satorras and Vespignani, 2002).** Under the hypotheses above, uniform immunization at coverage $g$ prevents an endemic state if and only if $\lambda(1-g)\le\lambda_c$, so the minimal sufficient uniform coverage is

$$
g_c=\max\Bigl\{0,\ 1-\frac{\langle k\rangle}{\lambda\,\langle k^2\rangle}\Bigr\},
$$

which tends to $1$ for every fixed $\lambda$ whenever $\langle k^2\rangle\to\infty$; targeted immunization prevents an endemic state if and only if $\lambda\sum_{k\le k_t}k^2P(k)\le\langle k\rangle$, which for each $\lambda$ holds for a cutoff $k_t$ with finite immunized fraction $\sum_{k>k_t}P(k)$, and for the Barabási–Albert distribution $P(k)=2m^2k^{-3}$ in the continuum approximation the critical targeted fraction is $e^{-2/(m\lambda)}$.

## Depends on

None.

## Proof depends on

- [Heterogeneous mean-field network SIS model](../../../../GraphTheory/social-networks/complex-network-structure-and-cascades/heterogeneous-mean-field-network-sis-model.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Heterogeneous mean-field SIS equations and the threshold $\langle k\rangle/\langle k^2\rangle$.
2. Uniform immunization as rescaling of the spreading rate and the critical coverage $g_c$.
3. Targeted immunization as truncation of the degree distribution and asymptotics of the critical fraction.

## Sources

- [R. Pastor-Satorras and A. Vespignani, *Immunization of complex networks*, Physical Review E 65 (2002), 036104](https://doi.org/10.1103/PhysRevE.65.036104)
