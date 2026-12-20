# Roberts–Scott–Backus frozen-flux null-flux theorem

Roberts and Scott (1965, §2, eq. (14), p. 146) state that if the core is a perfect conductor, the radial magnetic field on the core–mantle boundary is carried by the surface flow. Backus (1968), as presented in Backus, Parker and Constable (1996, Ch. 6, §6.4.2, pp. 254-260), states that the flux through every patch bounded by a curve of zero radial field is then constant in time.

Let the core be $\{|\mathbf{x}|<c\}$ and let $S=\{|\mathbf{x}|=c\}$. The core is a perfectly conducting fluid with a smooth velocity $\mathbf{u}$, satisfying $\mathbf{u}\cdot\hat{\mathbf{r}}=0$ on $S$. The mantle $\{|\mathbf{x}|>c\}$ is an electrical insulator. The field $\mathbf{B}$ is smooth up to $S$ from inside, satisfies the ideal induction equation $\partial_t\mathbf{B}=\nabla\times(\mathbf{u}\times\mathbf{B})$ in the core, and has its normal component $B_r$ continuous across $S$. Let $\mathbf{u}_H$ be the restriction of $\mathbf{u}$ to $S$, and $\nabla_H$ the surface gradient on $S$. Under these hypotheses:

1. Roberts and Scott (1965, §2, eq. (14), p. 146) state that $B_r$ satisfies the surface conservation law below on $S$:

    $$
    \partial_tB_r+\nabla_H\cdot(\mathbf{u}_HB_r)=0.
    $$

2. Backus (1968), as presented in Backus, Parker and Constable (1996, Ch. 6, §6.4.2, pp. 254-260), states the following. Let $\Sigma_0\subset{S}$ be a closed region bounded by a smooth curve on which $B_r=0$ and $\nabla_HB_r\ne\mathbf{0}$. Let $\Sigma(t)$ be its image under the flow of $\mathbf{u}_H$ on $S$. Then $\Sigma(t)$ is again bounded by a null-flux curve, and:

    $$
    \frac{d}{dt}\int_{\Sigma(t)}B_r\,dS=0.
    $$

3. Backus (1968), as presented in Backus, Parker and Constable (1996, Ch. 6, §6.4.2, pp. 254-260), states the following. Suppose every zero of $B_r$ on $S$ is regular, meaning $\nabla_HB_r\ne\mathbf{0}$ there. Then the number and topology of the null-flux curves, the flux through each patch they bound, and the total unsigned flux are all invariant:

    $$
    \frac{d}{dt}\int_S|B_r|\,dS=0.
    $$

## Depends on

- [Mie–Elsasser poloidal–toroidal decomposition on spherical shells](mie-elsasser-poloidal-toroidal-decomposition.md)

## Proof depends on

None.

## Sources

- Roberts, P. H. and Scott, S. (1965). On analysis of the secular variation. 1. A hydromagnetic constraint: theory. *Journal of Geomagnetism and Geoelectricity* 17(2), pp. 137-151, [DOI:10.5636/jgg.17.137](https://doi.org/10.5636/jgg.17.137), §2, eq. (14), p. 146, credited for part 1 only (not read; unverified).
- Backus, G. E. (1968). Kinematics of geomagnetic secular variation in a perfectly conducting core. *Philosophical Transactions of the Royal Society of London A* 263(1141), pp. 239-266, [DOI:10.1098/rsta.1968.0014](https://doi.org/10.1098/rsta.1968.0014), credited for parts 2 and 3 as presented in Backus, Parker and Constable (1996), Ch. 6, §6.4.2, pp. 254-260 (not read; unverified).
- Backus, G., Parker, R. and Constable, C. (1996). *Foundations of Geomagnetism*, 1st edition. Cambridge University Press, Ch. 6, §6.4.1 "The Hypothesis of Roberts and Scott" (pp. 247-254), credited for its presentation of part 1, and §6.4.2 "Null-Flux Curves" (pp. 254-260), credited for parts 2 and 3 (not read; unverified).
