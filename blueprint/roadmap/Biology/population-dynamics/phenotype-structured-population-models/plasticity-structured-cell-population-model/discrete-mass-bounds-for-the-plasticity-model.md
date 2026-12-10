# Discrete mass bounds for the plasticity model

This page concerns the total mass of the finite-volume semi-discretisation of a population model of cells structured by viability, fecundity and plasticity, with logistic competition. It asks between which levels this discrete total population stays for all times.

**Model.** Cells carry a trait $z = (x, y, \theta)$: viability $x$, fecundity $y$ and plasticity $\theta$, with $(x, y) \in \Omega = \{C(x, y) \le K\} \subset [0,1]^2$ (a constraint between traits, given by a regular function $C : \mathbb{R}^2 \to \mathbb{R}$ and a constant $K > 0$) and $\theta \in [0,1]$, so $z \in D = \Omega \times [0,1]$. The density $n(t, z) \ge 0$ solves

$$\partial_t n + \nabla \cdot \big(V n - A(\theta)\nabla n\big) = \big(r(z) - d(z)\rho(t)\big) n, \qquad \rho(t) = \int_D n(t, z)\,dz,$$

with zero-flux boundary condition $(V n - A(\theta)\nabla n)\cdot \mathbf{n} = 0$ on $\partial D$, where $\mathbf{n}$ is the outward unit normal, and $n(0, \cdot) = n_0$. Here $\rho(t)$ is the total population, so $\rho(0) = \int_D n_0(z)\,dz$ is the initial mass, $A(\theta) = \mathrm{diag}(a_{11}(\theta), a_{22}(\theta), a_{33})$ models non-genetic epimutations (strictly positive, $a_{11}, a_{22}$ non-decreasing in $\theta$), $V(t, z)$ is a continuously differentiable stress-induced drift, and $0 < r_- \le r(z) \le r_+$, $0 < d_- \le d(z) \le d_+$.

**Finite-volume semi-discretisation.** A set $D_h \supset D$ is covered by $N$ disjoint cubic cells $D_j$ of side length $h$, the cell size. Integrating the equation over each cell gives the system of ordinary differential equations

$$\frac{d}{dt}\nu_j(t) = M_j(t, \nu(t))\,\nu_j(t) + \sum_{l \in N_j} B_{jl}(t)\,\nu_l(t), \qquad \nu_j(0) = \frac{1}{h^3}\int_{D_j} n_0(z)\,dz,$$

where $\nu_j(t)$ approximates the average of $n(t, \cdot)$ over $D_j$, $N_j$ is the set of indices of the neighbours of $D_j$, and the coefficients $M_j$ and $B_{jl}$ are functions of $V$, $A(\theta)$, $r$ and $d$. Its total mass is $\rho_h(t) = \sum_j h^3 \nu_j(t)$; with $n_0$ extended by zero outside $D$, $\rho_h(0) = \rho(0)$.

**Proposition.** For non-negative initial data, the total mass of the finite-volume semi-discretisation obeys

$$\min\Big\{\rho(0), \frac{r_-}{d_+}\Big\} \le \rho_h(t) \le \max\Big\{\rho(0), \frac{r_+}{d_-}\Big\}, \qquad t \ge 0.$$

## Expansion

Integrating the finite-volume system over all cells cancels the conservative flux terms, leaving $\rho_h' = \sum_j (r_j - d_j \rho_h) h^3 \nu_j$, where $r_j$ and $d_j$ are the values of $r$ and $d$ on the cell $D_j$. So $(r_- - d_+\rho_h)\rho_h \le \rho_h' \le (r_+ - d_-\rho_h)\rho_h$, and the logistic comparison gives the mass bounds; these rule out finite-time blow-up of the Lipschitz ODE system.

## Sources

- F. E. Alvarez, J. A. Carrillo, J. Clairambault, *Evolution of a structured cell population endowed with plasticity of traits under constraints on and between the traits*, J. Math. Biol. 85 (2022), 64 (Proposition 4). <https://doi.org/10.1007/s00285-022-01820-5> (PMCID: PMC9636305)
