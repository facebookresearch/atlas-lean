# Implicit time scheme for the plasticity model

This page concerns an implicit discretisation in time of the finite-volume semi-discretisation of a population model of cells structured by viability, fecundity and plasticity, with the cell size held fixed. It asks when the fully discrete scheme is solvable and non-negative, and whether it approaches the semi-discrete solution as the time step shrinks.

**Model.** Cells carry a trait $z = (x, y, \theta)$: viability $x$, fecundity $y$ and plasticity $\theta$, with $(x, y) \in \Omega = \{C(x, y) \le K\} \subset [0,1]^2$ (a constraint between traits, given by a regular function $C : \mathbb{R}^2 \to \mathbb{R}$ and a constant $K > 0$) and $\theta \in [0,1]$, so $z \in D = \Omega \times [0,1]$. The density $n(t, z) \ge 0$ solves

$$\partial_t n + \nabla \cdot \big(V n - A(\theta)\nabla n\big) = \big(r(z) - d(z)\rho(t)\big) n, \qquad \rho(t) = \int_D n(t, z)\,dz,$$

with zero-flux boundary condition $(V n - A(\theta)\nabla n)\cdot \mathbf{n} = 0$ on $\partial D$, where $\mathbf{n}$ is the outward unit normal, and $n(0, \cdot) = n_0$. Here $\rho(t)$ is the total population, $A(\theta) = \mathrm{diag}(a_{11}(\theta), a_{22}(\theta), a_{33})$ models non-genetic epimutations (strictly positive, $a_{11}, a_{22}$ non-decreasing in $\theta$), $V(t, z)$ is a continuously differentiable stress-induced drift, and $0 < r_- \le r(z) \le r_+$, $0 < d_- \le d(z) \le d_+$.

**Finite-volume semi-discretisation.** A set $D_h \supset D$ is covered by $N$ disjoint cubic cells $D_j$ of side length $h$, the cell size. Integrating the equation over each cell gives the semi-discrete system of ordinary differential equations

$$\frac{d}{dt}\nu_j(t) = M_j(t, \nu(t))\,\nu_j(t) + \sum_{l \in N_j} B_{jl}(t)\,\nu_l(t), \qquad \nu_j(0) = \nu_j^0,$$

where $\nu_j(t)$ approximates the average of the density over $D_j$, $N_j$ is the set of indices of the neighbours of $D_j$, and the coefficients $M_j$ and $B_{jl}$ are functions of $V$, $A(\theta)$, $r$ and $d$. Its initial mass is $\rho_h(0) = \sum_j h^3 \nu_j^0$, and $\bar\rho = \max\{\rho_h(0), r_+/d_-\}$ is the upper mass bound.

**Implicit time discretisation.** For a time step $\Delta t > 0$ let $t_k = k\Delta t$. The scheme computes values $\nu_j^k$ that approximate $\nu_j(t_k)$, starting from the initial values $\nu_j^0$, by an implicit (backward) time step of the finite-volume system, which determines $\nu^{k+1}$ from $\nu^k$ by solving a system of equations. Its piecewise-constant interpolants are $\nu^j_{\Delta t}(t) = \sum_{k=0}^{K} \nu_j^k\,\mathbb{1}_{(t_k, t_{k+1})}(t)$, with $K$ the number of time steps up to the final time $T > 0$.

**Theorem.** Let $T > 0$ and let the initial values $\nu_j^0$ be non-negative. An implicit time discretisation of the finite-volume system with step $\Delta t < 1/\big(\sqrt{r_+ + d_+\bar\rho} + \sqrt{d_+\bar\rho}\big)^2$ has a unique non-negative solution $\nu_j^k$, and for each fixed $h$ its piecewise-constant interpolants $\nu^j_{\Delta t}$ converge strongly in $(L^2(0,T))^N$, $N$ the number of cells, to the solution of the semi-discrete finite-volume system as $\Delta t \to 0$.

## Expansion

For the implicit scheme the step-size condition makes the linear system matrix an M-matrix, preserving positivity.

## Sources

- F. E. Alvarez, J. A. Carrillo, J. Clairambault, *Evolution of a structured cell population endowed with plasticity of traits under constraints on and between the traits*, J. Math. Biol. 85 (2022), 64 (Theorem 15). <https://doi.org/10.1007/s00285-022-01820-5> (PMCID: PMC9636305)
