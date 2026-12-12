# Tilman resource-ratio coexistence and stability criterion

For two species competing for two essential resources with opposite trade-off $R_{11}^* < R_{21}^*$ and $R_{22}^* < R_{12}^*$, a unique interior coexistence equilibrium exists iff the supply lies inside the consumption-vector cone from $(R_{21}^*, R_{12}^*)$, and is locally asymptotically stable iff each species consumes proportionately more of its limiting resource.

**Setting.** Consider the Tilman two-essential-resource chemostat with $D > 0$, $c_{ij} > 0$, strictly increasing $C^1$ rates $\mu_{ij}$ with $\mu_{12}'(R_{12}^*) > 0$ and $\mu_{21}'(R_{21}^*) > 0$, and the competitive trade-off ordering

$$R_{11}^* < R_{21}^* \qquad \text{and} \qquad R_{22}^* < R_{12}^*.$$

At the ZNGI intersection point $R^* = (R_1^*, R_2^*) := (R_{21}^*, R_{12}^*)$, species $1$ is strictly limited by resource $2$ ($\mu_{12}(R_2^*) = D < \mu_{11}(R_1^*)$) and species $2$ is strictly limited by resource $1$ ($\mu_{21}(R_1^*) = D < \mu_{22}(R_2^*)$), so the vector field is $C^1$ in an open neighborhood of $R^*$.

**Theorem (Tilman resource-ratio coexistence and stability).** Assume $c_{12} c_{21} \ne c_{11} c_{22}$.

1. **Feasibility wedge:** A positive coexistence equilibrium $(N_1^*, N_2^*, R_1^*, R_2^*)$ with $N_1^*, N_2^* > 0$ exists if and only if the supply excess vector $(S_1 - R_1^*, S_2 - R_2^*)$ lies strictly in the positive conical hull of $c_1 = (c_{11}, c_{12})$ and $c_2 = (c_{21}, c_{22})$, equivalently

$$N_1^* = \frac{c_{22}(S_1 - R_1^*) - c_{21}(S_2 - R_2^*)}{c_{11} c_{22} - c_{12} c_{21}} > 0, \qquad N_2^* = \frac{c_{11}(S_2 - R_2^*) - c_{12}(S_1 - R_1^*)}{c_{11} c_{22} - c_{12} c_{21}} > 0.$$

2. **Exact stability criterion:** At this interior equilibrium, two eigenvalues of the $4 \times 4$ Jacobian equal $-D < 0$ (conservation relaxation), and the remaining two are the eigenvalues of the $2 \times 2$ reduced Jacobian with trace $-(a_1 N_1^* c_{12} + a_2 N_2^* c_{21}) < 0$ and determinant $a_1 a_2 N_1^* N_2^* (c_{12} c_{21} - c_{11} c_{22})$, where $a_1 = \mu_{12}'(R_2^*) > 0$ and $a_2 = \mu_{21}'(R_1^*) > 0$. Therefore $(N_1^*, N_2^*, R_1^*, R_2^*)$ is locally asymptotically stable if and only if

$$\frac{c_{12}}{c_{11}} > \frac{c_{22}}{c_{21}} \qquad \Longleftrightarrow \qquad c_{12} c_{21} - c_{11} c_{22} > 0,$$

and is an unstable saddle (producing priority-effect bistability) if $c_{12} c_{21} < c_{11} c_{22}$.

## Depends on

- [Tilman two-essential-resource chemostat model](tilman-two-essential-resource-chemostat-model.md)

## Proof depends on

- [Tilman two-essential-resource chemostat model](tilman-two-essential-resource-chemostat-model.md)

## Sources

- J. A. León and D. B. Tumpson, "Competition between two species for two complementary or substitutable resources", *Journal of Theoretical Biology* 50(1) (1975), 185–201, Sec. 3, Eqs. (16)–(23). <https://doi.org/10.1016/0022-5193(75)90032-6>
- D. Tilman, "Resources: A Graphical-Mechanistic Approach to Competition and Predation", *The American Naturalist* 116(3) (1980), 362–393, Sec. "Essential Resources". <https://doi.org/10.1086/283633>
