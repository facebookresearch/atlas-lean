# Implicit time scheme for the plasticity model

This page concerns an implicit discretisation in time of the finite-volume semi-discretisation of a population model of cells structured by viability, fecundity and plasticity, with the cell size held fixed. It asks when the fully discrete scheme is solvable and non-negative, and whether it approaches the semi-discrete solution as the time step shrinks.

**Model.** Cells carry a trait $z = (x, y, \theta)$: viability $x$, fecundity $y$ and plasticity $\theta$, with $(x, y) \in \Omega = \{C(x, y) \le K\} \subset [0,1]^2$ (a constraint between traits, given by a regular function $C : \mathbb{R}^2 \to \mathbb{R}$ and a constant $K > 0$) and $\theta \in [0,1]$, so $z \in D = \Omega \times [0,1]$. The density $n(t, z) \ge 0$ solves

$$\partial_t n + \nabla \cdot \big(V n - A(\theta)\nabla n\big) = \big(r(z) - d(z)\rho(t)\big) n, \qquad \rho(t) = \int_D n(t, z)\,dz,$$

with zero-flux boundary condition $(V n - A(\theta)\nabla n)\cdot \mathbf{n} = 0$ on $\partial D$, where $\mathbf{n}$ is the outward unit normal, and $n(0, \cdot) = n_0$. Here $\rho(t)$ is the total population, $A(\theta) = \mathrm{diag}(a_{11}(\theta), a_{22}(\theta), a_{33})$ models non-genetic epimutations (strictly positive, $a_{11}, a_{22}$ non-decreasing in $\theta$), $V(t, z)$ is a continuously differentiable stress-induced drift, and $0 < r_- \le r(z) \le r_+$, $0 < d_- \le d(z) \le d_+$.

**Finite-volume semi-discretisation.** For a positive integer $M$ let $h = 1/M$, the cell size, and let $D_1, \dots, D_N$ be the cubes $[\tfrac{i}{M}, \tfrac{i+1}{M}] \times [\tfrac{j}{M}, \tfrac{j+1}{M}] \times [\tfrac{k}{M}, \tfrac{k+1}{M}]$, $0 \le i, j, k < M$, that meet $D$; their union is $D_h \supset D$. The boundary of $D$ is regular enough (for example smooth or polygonal) that $|D_h \setminus D| \to 0$ as $h \to 0$. The equation is posed on $D_h$ with its zero-flux condition on $\partial D_h$, where $r$, $d$, $V$ and $A$ are smooth on $D_h$ with the same bounds, and $n_0$ is extended by zero outside $D$. Integrating the equation over each cell gives the semi-discrete system of ordinary differential equations

$$\frac{d}{dt}\nu_j(t) = M_j(t, \nu(t))\,\nu_j(t) + \sum_{l \in N_j} B_{jl}(t)\,\nu_l(t), \qquad \nu_j(0) = \nu_j^0,$$

where $\nu_j(t)$ approximates the average of the density over $D_j$, $N_j$ is the set of indices of the neighbours of $D_j$, and the coefficients are

$$M_j(t, \nu) = -\sum_{l \in N_j} \frac{|\Gamma_{jl}|}{h^3}\Big(u^+_{jl}(t) + \frac{A_{jl}}{|z_l - z_j|}\Big) + r_j - d_j\,\rho_h(t), \qquad B_{jl}(t) = \frac{|\Gamma_{jl}|}{h^3}\Big(-u^-_{jl}(t) + \frac{A_{jl}}{|z_l - z_j|}\Big).$$

Here $z_j$ is the centre of $D_j$; $\Gamma_{jl}$ is the common face of $D_j$ and $D_l$, $|\Gamma_{jl}|$ its area, $z_{jl}$ its centre, $\theta_{jl}$ the plasticity coordinate of $z_{jl}$ and $n_{jl}$ its unit normal pointing from $D_j$ to $D_l$; $u_{jl}(t) = V(t, z_{jl}) \cdot n_{jl}$, with $u^+_{jl} = \max\{u_{jl}, 0\}$ and $u^-_{jl} = \min\{u_{jl}, 0\}$; $A_{jl} = A(\theta_{jl})\, n_{jl} \cdot n_{jl}$; $r_j = r(z_j)$, $d_j = d(z_j)$; and $\rho_h(t) = \sum_l h^3 \nu_l(t)$. Its initial mass is $\rho_h(0) = \sum_j h^3 \nu_j^0$, and $\bar\rho = \max\{\rho_h(0), r_+/d_-\}$ is the upper mass bound.

**Implicit time discretisation.** For a time step $\Delta t > 0$ let $t_k = k\Delta t$. The scheme computes values $\nu_j^k$ that approximate $\nu_j(t_k)$, starting from the initial values $\nu_j^0$, by the implicit (backward Euler) step

$$\frac{\nu_j^{k+1} - \nu_j^k}{\Delta t} = M_j^{k+1}\,\nu_j^{k+1} + \sum_{l \in N_j} B_{jl}^{k+1}\,\nu_l^{k+1},$$

where $M_j^{k+1}$ and $B_{jl}^{k+1}$ are the coefficients above at time $t_{k+1}$, with $\rho_h(t_{k+1})$ replaced by $\sum_l h^3 \nu_l^{k+1}$. Its piecewise-constant interpolants are $\nu^j_{\Delta t}(t) = \sum_{k=0}^{K_T} \nu_j^k\,\mathbb{1}_{(t_k, t_{k+1})}(t)$, with $K_T$ the number of time steps up to the final time $T > 0$.

**Theorem.** Let $T > 0$ and let the initial values $\nu_j^0$ be non-negative. The implicit scheme with step $\Delta t < 1/\big(\sqrt{r_+ + d_+\bar\rho} + \sqrt{d_+\bar\rho}\big)^2$ has a unique non-negative solution $\nu_j^k$, and for each fixed $h$ its piecewise-constant interpolants $\nu^j_{\Delta t}$ converge strongly in $(L^2(0,T))^N$, $N$ the number of cells, to the solution of the semi-discrete finite-volume system as $\Delta t \to 0$.

## Depends on

None.

## Proof depends on

- [Discrete mass bounds for the plasticity model](discrete-mass-bounds-for-the-plasticity-model.md)
- [Brouwer's fixed-point theorem for the standard simplex](../../../../../Topology/algebraic-topology/fixed-points-antipodal-maps/brouwer-fixed-point-theorem/exists-fixed-point.md)

## Sources

- F. E. Alvarez, J. A. Carrillo, J. Clairambault, *Evolution of a structured cell population endowed with plasticity of traits under constraints on and between the traits*, J. Math. Biol. 85 (2022), 64 (Section 2 (The model: problem (1)–(3), hypotheses (H1)–(H4), variational formulation (4)); Section 3 (finite-volume scheme (16)–(17)); scheme (40), condition (41), Theorem 15). <https://doi.org/10.1007/s00285-022-01820-5> (PMCID: PMC9636305)
