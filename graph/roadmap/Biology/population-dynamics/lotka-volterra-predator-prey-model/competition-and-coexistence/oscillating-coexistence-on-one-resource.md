# Oscillating coexistence of two consumers on one biotic resource

Two consumer species can coexist on a single biotic resource without settling
at fixed densities, even in a spatially homogeneous, time-independent environment.
Here persistence means that the system has an attractor block bounded away
from all three coordinate planes.

In the example of Armstrong and McGehee, write $x_1,x_2$ for the consumer
densities and $R$ for the resource density, all nonnegative. Consumption per
individual saturates for the first consumer but not for the second:

$$
u_1(R)=\frac{\eta_1 R}{R+\Gamma}, \qquad u_2(R)=\eta_2 R.
$$

The equations are

$$
\begin{aligned}
\dot x_i &= x_i\bigl(c_i u_i(R)-m_i\bigr), \qquad i=1,2, \\
\dot R &= rR(1-R/K)-x_1u_1(R)-x_2u_2(R).
\end{aligned}
$$

All parameters are positive: $m_i$ are mortality rates, $c_i$ conversion
efficiencies, $\eta_i$ consumption coefficients, $\Gamma$ the half-saturation
level, $r$ the intrinsic resource growth rate and $K$ the carrying capacity.
The simulation in Figure 1 uses $(m_1,c_1,\eta_1)=(0.1,0.3,0.5)$,
$(m_2,c_2,\eta_2)=(0.11,0.33,0.003)$ and $(\Gamma,r,K)=(50,0.1,300)$.
The apparent cycle in that simulation is not a proof of a periodic orbit.

## Depends on

- [Consumer growth through shared limiting factors](limiting-factors-and-consumer-growth.md)

## Expansion

1. Specify the trapping conditions on the attractor block and the parameter hypotheses for its existence in the two-consumer system.
2. Treat separately the existence of a nonconstant periodic solution with all three densities strictly positive. Identify the parameter regime for which periodicity is proved, rather than inferred from the simulation.

## Sources

Armstrong and McGehee discuss Koch's example and give equations (9a–c) and
Figure 1 in Section 2, pp. 154–157. The persistence criterion is Definition 2
on p. 158. Section 4, p. 160, reports the attractor block result of McGehee and
Armstrong (1977); see also Figure 5, p. 161.

- R. A. Armstrong and R. McGehee, Competitive exclusion, Am. Nat. 115 (1980), 151–170, Introduction and Sections 1 and 2. <https://doi.org/10.1086/283553>
