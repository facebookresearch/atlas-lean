# Kerner's statistical mechanics of conservative Lotka-Volterra systems

Conservative Volterra predator–prey systems with antisymmetric interactions satisfy a Liouville theorem in logarithmic coordinates, so Gibbs ensembles in the conserved Volterra quantity are invariant.

Let $N_i' = N_i\bigl(\epsilon_i + \beta_i^{-1}\sum_j \alpha_{ij}N_j\bigr)$, $1 \le i \le n$, with $\beta_i > 0$, $\alpha_{ij} = -\alpha_{ji}$ (so $\alpha_{ii} = 0$), and a positive equilibrium $q$. Set $v_i = \ln(N_i/q_i)$ and $\tau_i = \beta_i q_i$, and define $G(v) = \sum_i \tau_i(e^{v_i} - v_i)$.

**Theorem (Kerner, 1957).** $G$ is conserved, the flow in the variables $v$ preserves Lebesgue measure (Liouville theorem), and hence for every $\theta > 0$ the probability density proportional to $e^{-G(v)/\theta}$ is invariant; under it the $N_i$ are independent with gamma-distributed laws:

$$
\frac{dG}{dt} = 0, \qquad \sum_i \frac{\partial \dot v_i}{\partial v_i} = 0, \qquad \rho_\theta(v) \propto \exp\bigl(-G(v)/\theta\bigr).
$$

Ensemble averages give equipartition-type laws such as $\langle \tau_i (N_i/q_i - 1)^2 \rangle$ depending only on $\theta$.

## Depends on

None.

## Proof depends on

- [First integral of the Lotka–Volterra system](../../../../../Biology/population-dynamics/lotka-volterra-predator-prey-model/first-integral.md)
- [Gibbs variational principle](../../../../../InformationTheory/information-inequalities/donsker-varadhan-variational-formula/is-greatest-integral-sub-kl-div.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Conservative Volterra systems and the antisymmetric interaction matrix.
2. Conservation of G and the divergence-free property in logarithmic coordinates.
3. Invariant Gibbs ensembles, gamma marginals and equipartition laws.

## Sources

- [E. H. Kerner, *A statistical mechanics of interacting biological species*, Bull. Math. Biophys. 19 (1957), 121-146](https://doi.org/10.1007/BF02477883)
