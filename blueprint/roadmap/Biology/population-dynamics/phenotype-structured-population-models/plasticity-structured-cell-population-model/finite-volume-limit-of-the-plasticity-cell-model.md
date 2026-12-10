# Finite-volume limit of the plasticity cell model

This page concerns a finite-volume semi-discretisation, in the trait variables, of a population model of cells structured by viability, fecundity and plasticity. It asks whether the piecewise-constant approximations that this scheme produces approach the weak solution of the continuous problem as the cells shrink.

**Model.** Cells carry a trait $z = (x, y, \theta)$: viability $x$, fecundity $y$ and plasticity $\theta$, with $(x, y) \in \Omega = \{C(x, y) \le K\} \subset [0,1]^2$ (a constraint between traits, given by a regular function $C : \mathbb{R}^2 \to \mathbb{R}$ and a constant $K > 0$) and $\theta \in [0,1]$, so $z \in D = \Omega \times [0,1]$. The density $n(t, z) \ge 0$ solves

$$\partial_t n + \nabla \cdot \big(V n - A(\theta)\nabla n\big) = \big(r(z) - d(z)\rho(t)\big) n, \qquad \rho(t) = \int_D n(t, z)\,dz,$$

with zero-flux boundary condition $(V n - A(\theta)\nabla n)\cdot \mathbf{n} = 0$ on $\partial D$, where $\mathbf{n}$ is the outward unit normal, and $n(0, \cdot) = n_0$. Here $\rho(t)$ is the total population, $A(\theta) = \mathrm{diag}(a_{11}(\theta), a_{22}(\theta), a_{33})$ models non-genetic epimutations (strictly positive, $a_{11}, a_{22}$ non-decreasing in $\theta$), $V(t, z)$ is a continuously differentiable stress-induced drift, and $0 < r_- \le r(z) \le r_+$, $0 < d_- \le d(z) \le d_+$.

**Weak solution.** For $T > 0$ let $X_T = C([0,T]; L^2(D)) \cap L^2(0,T; H^1(D)) \cap H^1(0,T; H^1(D)')$, where $H^1(D)'$ is the dual space of $H^1(D)$ and $\langle \cdot, \cdot \rangle$ is the duality product. A function $n \in X_T$ is a weak solution on $[0,T]$ if, for every $\varphi \in X_T$ and every $t \in [0,T]$,

$$(n(t), \varphi(t))_{L^2(D)} = (n_0, \varphi(0))_{L^2(D)} + \int_0^t \big(\langle Q[n](s), \varphi(s)\rangle + \langle \partial_s \varphi(s), n(s)\rangle\big)\,ds,$$

with $\langle Q[n], \varphi\rangle = \int_D \big(-A\nabla n \cdot \nabla\varphi + V n \cdot \nabla\varphi + (r(z) - \rho\, d(z)) n \varphi\big)\,dz$. It is global if it is a weak solution on $[0,T]$ for every $T > 0$.

**Finite-volume semi-discretisation.** A set $D_h \supset D$ is covered by $N$ disjoint cubic cells $D_j$ of side length $h$, the cell size. Integrating the equation over each cell gives the system of ordinary differential equations

$$\frac{d}{dt}\nu_j(t) = M_j(t, \nu(t))\,\nu_j(t) + \sum_{l \in N_j} B_{jl}(t)\,\nu_l(t), \qquad \nu_j(0) = \frac{1}{h^3}\int_{D_j} n_0(z)\,dz,$$

where $\nu_j(t)$ approximates the average of $n(t, \cdot)$ over $D_j$, $N_j$ is the set of indices of the neighbours of $D_j$, and the coefficients $M_j$ and $B_{jl}$ are functions of $V$, $A(\theta)$, $r$ and $d$. Its piecewise-constant reconstruction is $\tilde n_h(t, z) = \sum_j \nu_j(t)\,\mathbb{1}_{D_j \cap D}(z)$, and $D_T = (0,T) \times D$.

**Theorem.** Let $n_0 \in L^p(D)$ with $p > 2$ be non-negative and let $n$ be the unique global non-negative weak solution of the problem. It is the $L^2(D_T)$ limit, as the cell size $h \to 0$, of a finite-volume semi-discretisation: $\tilde n_h \to n$ in $L^2(D_T)$ for every $T > 0$.

## Expansion

Discrete gradient and $L^2$ estimates on the semi-discrete solutions give compactness, and the limit is a weak solution.

## Sources

- F. E. Alvarez, J. A. Carrillo, J. Clairambault, *Evolution of a structured cell population endowed with plasticity of traits under constraints on and between the traits*, J. Math. Biol. 85 (2022), 64 (Theorem 2). <https://doi.org/10.1007/s00285-022-01820-5> (PMCID: PMC9636305)
