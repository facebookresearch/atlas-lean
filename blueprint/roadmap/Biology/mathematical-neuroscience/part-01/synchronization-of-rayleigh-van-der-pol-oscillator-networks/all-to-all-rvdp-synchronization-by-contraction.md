# All-to-all RvdP synchronization by contraction

This page asks for which coupling strengths a network of non-identical Rayleigh–van der Pol (RvdP) oscillators, coupled diffusively in the full state on the complete graph, keeps its synchronization error in a bounded region. It answers this by contraction of a virtual system with averaged parameters.

**Model.** Node $i \in \{1,\dots,N\}$ of a simple undirected connected graph with adjacency $(a_{ij})$ and degree $N_i$ has state $x_i = (x_{i1}, x_{i2}) \in \mathbb{R}^2$ (position, velocity) and parameters $\vartheta_i = (\alpha_i,\beta_i,\gamma_i,\omega_i)$:

$$\dot x_{i1} = x_{i2}, \qquad \dot x_{i2} = -\bigl(\alpha_i x_{i1}^2 + \beta_i x_{i2}^2 - \gamma_i\bigr)x_{i2} - \omega_i^2 x_{i1} + u_{i},$$

the hybrid Rayleigh–van der Pol (HKB) oscillator. Under **full-state diffusive coupling** the whole state is driven,

$$\dot x_i = f_i(x_i) - \frac{c}{N_i}\sum_{j=1}^N a_{ij}\,(x_i - x_j), \qquad c > 0,$$

with $f_i$ the uncoupled vector field. Let $\bar x = \frac1N\sum_j x_j$, $e_i = x_i - \bar x$ and $\eta(t) = \|(e_1,\dots,e_N)\|_2$. The network achieves **bounded synchronization** if for every initial condition there are $\epsilon > 0$ and $\hat t$, both depending on it, with $\eta(t) \le \epsilon$ for all $t > \hat t$.

**Virtual system.** On the complete graph every node has $N_i = N-1$ neighbours, so the coupling reads $-\hat c\sum_{j=1}^N a_{ij}(x_i - x_j)$ with $\hat c = c/(N-1)$. Let $\tilde\alpha,\tilde\beta,\tilde\gamma,\tilde\omega$ be the averages of the $\alpha_i,\beta_i,\gamma_i,\omega_i$, for example $\tilde\alpha = \frac1N\sum_i \alpha_i$. The virtual system is a dynamical system in an auxiliary state $z = (z_1,z_2) \in \mathbb{R}^2$, built with these averaged parameters, whose particular solutions are the node trajectories: substituting the state of node $i$ for $z$ returns the dynamics of node $i$. Its Jacobian is

$$J(t,z) = \begin{pmatrix} -\hat c N & 1 \\ -(2\tilde\alpha z_2 z_1 + \tilde\omega^2) & -\tilde\alpha z_1^2 - 3\tilde\beta z_2^2 - \hat c N + \tilde\gamma \end{pmatrix}.$$

The numbers $z_1^{\max}$ and $z_2^{\max}$ bound $|z_1|$ and $|z_2|$ along the trajectories of the virtual system.

**Theorem.** On the unweighted complete graph ($a_{ij} = 1$ for $i \ne j$), assuming $\tilde\alpha, \tilde\beta > 0$, if the virtual system's trajectories satisfy $|z_1| \le z_1^{\max}$, $|z_2| \le z_2^{\max}$ and, with $\tilde\alpha,\tilde\beta,\tilde\omega,\tilde\gamma$ the parameter averages,
$$\frac{N-1}{N}\bigl(2\tilde\alpha z_1^{\max}z_2^{\max} + \tilde\omega^2 + \tilde\gamma\bigr) < c < \frac{N-1}{N},$$
then bounded synchronization is achieved.

## Expansion

Contraction route: build a virtual system whose particular solutions are the node trajectories, with averaged parameters, and verify that its Jacobian has a negative matrix measure using sign and magnitude conditions on the Jacobian entries; contraction of the virtual system yields complete synchronization for identical nodes and bounded synchronization under parameter mismatch.

## Sources

- F. Alderisio, B. G. Bardy, M. di Bernardo, "Entrainment and synchronization in networks of Rayleigh–van der Pol oscillators with diffusive and Haken–Kelso–Bunz couplings", Biological Cybernetics 110 (2016) 151–169, Theorem 1, <https://doi.org/10.1007/s00422-016-0685-7>, PMCID PMC4903116.
- H. Haken, J. A. S. Kelso, H. Bunz, "A theoretical model of phase transitions in human hand movements", Biological Cybernetics 51 (1985) 347–356, <https://doi.org/10.1007/BF00336922>.
