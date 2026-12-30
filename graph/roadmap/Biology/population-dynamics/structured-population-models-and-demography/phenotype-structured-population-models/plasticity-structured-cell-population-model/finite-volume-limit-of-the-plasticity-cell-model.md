# Finite-volume limit of the plasticity cell model

This page concerns a finite-volume semi-discretisation, in the trait variables, of a population model of cells structured by viability, fecundity and plasticity. It asks whether the piecewise-constant approximations that this scheme produces approach the weak solution of the continuous problem as the cells shrink.

**Model.** Cells carry a trait $z = (x, y, \theta)$: viability $x$, fecundity $y$ and plasticity $\theta$, with $(x, y) \in \Omega = \{C(x, y) \le K\} \subset [0,1]^2$ (a constraint between traits, given by a regular function $C : \mathbb{R}^2 \to \mathbb{R}$ and a constant $K > 0$) and $\theta \in [0,1]$, so $z \in D = \Omega \times [0,1]$. The density $n(t, z) \ge 0$ solves

$$\partial_t n + \nabla \cdot \big(V n - A(\theta)\nabla n\big) = \big(r(z) - d(z)\rho(t)\big) n, \qquad \rho(t) = \int_D n(t, z)\,dz,$$

with zero-flux boundary condition $(V n - A(\theta)\nabla n)\cdot \mathbf{n} = 0$ on $\partial D$, where $\mathbf{n}$ is the outward unit normal, and $n(0, \cdot) = n_0$. Here $\rho(t)$ is the total population, $A(\theta) = \mathrm{diag}(a_{11}(\theta), a_{22}(\theta), a_{33})$ models non-genetic epimutations (strictly positive, $a_{11}, a_{22}$ non-decreasing in $\theta$), $V(t, z)$ is a continuously differentiable stress-induced drift, and $0 < r_- \le r(z) \le r_+$, $0 < d_- \le d(z) \le d_+$.

**Weak solution.** For $T > 0$ let $X_T = C([0,T]; L^2(D)) \cap L^2(0,T; H^1(D)) \cap H^1(0,T; H^1(D)')$, where $H^1(D)'$ is the dual space of $H^1(D)$ and $\langle \cdot, \cdot \rangle$ is the duality product. A function $n \in X_T$ is a weak solution on $[0,T]$ if, for every $\varphi \in X_T$ and every $t \in [0,T]$,

$$(n(t), \varphi(t))_{L^2(D)} = (n_0, \varphi(0))_{L^2(D)} + \int_0^t \big(\langle Q[n](s), \varphi(s)\rangle + \langle \partial_s \varphi(s), n(s)\rangle\big)\,ds,$$

with $\langle Q[n], \varphi\rangle = \int_D \big(-A\nabla n \cdot \nabla\varphi + V n \cdot \nabla\varphi + (r(z) - \rho\, d(z)) n \varphi\big)\,dz$. It is global if it is a weak solution on $[0,T]$ for every $T > 0$.

**Finite-volume semi-discretisation.** For a positive integer $M$ let $h = 1/M$, the cell size, and let $D_1, \dots, D_N$ be the cubes $[\tfrac{i}{M}, \tfrac{i+1}{M}] \times [\tfrac{j}{M}, \tfrac{j+1}{M}] \times [\tfrac{k}{M}, \tfrac{k+1}{M}]$, $0 \le i, j, k < M$, that meet $D$; their union is $D_h \supset D$. The boundary of $D$ is regular enough (for example smooth or polygonal) that $|D_h \setminus D| \to 0$ as $h \to 0$. The equation is posed on $D_h$ with its zero-flux condition on $\partial D_h$, where $r$, $d$, $V$ and $A$ are smooth on $D_h$ with the same bounds, and $n_0$ is extended by zero outside $D$. Integrating the equation over each cell gives the system of ordinary differential equations

$$\frac{d}{dt}\nu_j(t) = M_j(t, \nu(t))\,\nu_j(t) + \sum_{l \in N_j} B_{jl}(t)\,\nu_l(t), \qquad \nu_j(0) = \frac{1}{h^3}\int_{D_j} n_0(z)\,dz,$$

where $\nu_j(t)$ approximates the average of $n(t, \cdot)$ over $D_j$, $N_j$ is the set of indices of the neighbours of $D_j$, and the coefficients are

$$M_j(t, \nu) = -\sum_{l \in N_j} \frac{|\Gamma_{jl}|}{h^3}\Big(u^+_{jl}(t) + \frac{A_{jl}}{|z_l - z_j|}\Big) + r_j - d_j\,\rho_h(t), \qquad B_{jl}(t) = \frac{|\Gamma_{jl}|}{h^3}\Big(-u^-_{jl}(t) + \frac{A_{jl}}{|z_l - z_j|}\Big).$$

Here $z_j$ is the centre of $D_j$; $\Gamma_{jl}$ is the common face of $D_j$ and $D_l$, $|\Gamma_{jl}|$ its area, $z_{jl}$ its centre, $\theta_{jl}$ the plasticity coordinate of $z_{jl}$ and $n_{jl}$ its unit normal pointing from $D_j$ to $D_l$; $u_{jl}(t) = V(t, z_{jl}) \cdot n_{jl}$, with $u^+_{jl} = \max\{u_{jl}, 0\}$ and $u^-_{jl} = \min\{u_{jl}, 0\}$; $A_{jl} = A(\theta_{jl})\, n_{jl} \cdot n_{jl}$; $r_j = r(z_j)$, $d_j = d(z_j)$; and $\rho_h(t) = \sum_l h^3 \nu_l(t)$. Its piecewise-constant reconstruction is $\tilde n_h(t, z) = \sum_j \nu_j(t)\,\mathbb{1}_{D_j \cap D}(z)$, and $D_T = (0,T) \times D$.

**Theorem.** Let $n_0 \in L^p(D)$ with $p > 2$ be non-negative and let $n$ be the unique global non-negative weak solution of the problem. It is the $L^2(D_T)$ limit, as the cell size $h \to 0$, of the finite-volume semi-discretisation above: $\tilde n_h \to n$ in $L^2(D_T)$ for every $T > 0$.

## Depends on

- [Well-posedness of the plasticity cell model](well-posedness-of-the-plasticity-cell-model.md)

## Proof depends on

- [Discrete mass bounds for the plasticity model](discrete-mass-bounds-for-the-plasticity-model.md)

## Sources

- F. E. Alvarez, J. A. Carrillo, J. Clairambault, *Evolution of a structured cell population endowed with plasticity of traits under constraints on and between the traits*, J. Math. Biol. 85 (2022), 64 (Section 2 (The model: problem (1)–(3), hypotheses (H1)–(H4), variational formulation (4)); Section 3 (finite-volume scheme (16)–(17)), Theorem 2). <https://doi.org/10.1007/s00285-022-01820-5> (PMCID: PMC9636305)
