# Roberts–Scott–Backus frozen-flux null-flux theorem

If the core is a perfect conductor, the radial magnetic field on the core–mantle boundary is carried by the surface flow. The flux through every patch bounded by a curve of zero radial field is then constant in time.

## Statement

Let the core be $\{|\mathbf{x}|<c\}$ and let $S=\{|\mathbf{x}|=c\}$. The core is a perfectly conducting fluid with a smooth velocity $\mathbf{u}$, satisfying $\mathbf{u}\cdot\hat{\mathbf{r}}=0$ on $S$. The mantle $\{|\mathbf{x}|>c\}$ is an electrical insulator. The field $\mathbf{B}$ is smooth up to $S$ from inside, satisfies the ideal induction equation $\partial_t\mathbf{B}=\nabla\times(\mathbf{u}\times\mathbf{B})$ in the core, and has its normal component $B_r$ continuous across $S$. Let $\mathbf{u}_H$ be the restriction of $\mathbf{u}$ to $S$, and $\nabla_H$ the surface gradient on $S$. Then:

1. $B_r$ satisfies the surface conservation law below on $S$:

$$
\partial_tB_r+\nabla_H\cdot(\mathbf{u}_HB_r)=0.
$$

2. Let $\Sigma_0\subset{S}$ be a closed region bounded by a smooth curve on which $B_r=0$ and $\nabla_HB_r\ne\mathbf{0}$. Let $\Sigma(t)$ be its image under the flow of $\mathbf{u}_H$ on $S$. Then $\Sigma(t)$ is again bounded by a null-flux curve, and:

$$
\frac{d}{dt}\int_{\Sigma(t)}B_r\,dS=0.
$$

3. Suppose every zero of $B_r$ on $S$ is regular, meaning $\nabla_HB_r\ne\mathbf{0}$ there. Then the number and topology of the null-flux curves, the flux through each patch they bound, and the total unsigned flux are all invariant:

$$
\frac{d}{dt}\int_S|B_r|\,dS=0.
$$

## Remarks

Part 1 is the radial component of the induction equation evaluated where $u_r=0$. Part 2 is Alfvén's theorem applied to surfaces on $S$. These are necessary conditions that a frozen-flux core flow imposes on observed secular variation. They constrain core-surface flow inversions, and Roberts and Scott noted that flux conservation through null-flux patches is a testable consequence.

## Depends on

- [Alfvén's frozen-in magnetic flux theorem](../kinematic-dynamo-and-antidynamo-theorems/alfven-frozen-in-magnetic-flux.md)
- [Mie–Elsasser poloidal–toroidal decomposition on spherical shells](mie-elsasser-poloidal-toroidal-decomposition.md)

## Proof depends on

- [Alfvén's frozen-in magnetic flux theorem](../kinematic-dynamo-and-antidynamo-theorems/alfven-frozen-in-magnetic-flux.md)

## Sources

- Roberts, P. H. and Scott, S. (1965). On analysis of the secular variation. 1. A hydromagnetic constraint: theory. *Journal of Geomagnetism and Geoelectricity* 17.
- Backus, G. E. (1968). Kinematics of geomagnetic secular variation in a perfectly conducting core. *Philosophical Transactions of the Royal Society of London A* 263.
- Backus, G., Parker, R. and Constable, C. (1996). *Foundations of Geomagnetism*. Cambridge University Press.
