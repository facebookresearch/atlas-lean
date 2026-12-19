# The missing secular actions in the planetary Kepler Hamiltonian

Consider one star of mass $\bar m_0$ and $N$ planets of masses $\mu\bar m_i$, with all masses positive and $\mu$ small. In heliocentric Poincaré variables write $\Lambda_i$ for the Kepler action associated with semi-major axis $a_i$, $\lambda_i$ for the fast longitude, and $z_i=(\eta_i,\xi_i,p_i,q_i)$ for the two secular pairs associated with eccentricity and inclination. Use gravitational constant one and set

$$
M_i=\bar m_0+\mu\bar m_i,\qquad m_i=\bar m_0\bar m_i/M_i,
\qquad \Lambda_i=m_i\sqrt{M_i a_i}.
$$

In these coordinates the planetary Hamiltonian has the split

$$
H=h_{\rm Kep}(\Lambda)+\mu f(\Lambda,\lambda,z),\qquad
h_{\rm Kep}=-\sum_{i=1}^N\frac{M_i^2m_i^3}{2\Lambda_i^2}.
$$

The Kepler term depends on only $N$ actions for a spatial problem with $3N$ degrees of freedom. The secular perturbation is the average of $f$ over the $N$ longitudes with normalized measure. The Lagrange–Laplace approximation retains its quadratic dependence on the small secular variables. In linear normal coordinates $(x_j,y_j)$ a diagonal quadratic term has the form $\sum_j\nu_j(x_j^2+y_j^2)/2$: its coefficients give the small-oscillation secular frequencies absent from $h_{\rm Kep}$.

## Depends on

- [Lagrange–Laplace secular stability](lagrange-laplace-secular-stability.md) for the linear secular approximation.
- [Hamiltonian vector field](../../../Physics/classical-mechanics/hamiltonian-and-lagrangian-mechanics/hamiltonian-vector-field.md)

## Proof depends on

None.

## Sources

- G. Pinzari, [*Aspects of the planetary Birkhoff normal form*](https://arxiv.org/pdf/1310.0181v3#page=2), §1.1, pp. 2–4, (1)–(4) and the secular average following (4); §4, (65), p. 28, for the action convention. [Regular and Chaotic Dynamics 18 (2013)](https://doi.org/10.1134/S1560354713060178).
- M. Sansottera, U. Locatelli and A. Giorgilli, [*On the stability of the secular evolution of the planar Sun–Jupiter–Saturn–Uranus system*](https://arxiv.org/pdf/1010.2609v3#page=10), §4, pp. 10–11, opening discussion and (13), for the quadratic approximation and the interpretation of the diagonal coefficients in their planar model. [Mathematics and Computers in Simulation 88 (2013)](https://doi.org/10.1016/j.matcom.2010.11.018).
