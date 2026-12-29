# Well-posedness of the plasticity cell model

This page concerns the initial-boundary value problem for a population of cells structured by viability, fecundity and plasticity traits under a constraint between the traits. It asks whether, for given initial data, the problem has a solution for all times, whether this solution is unique and whether it stays non-negative.

**Model.** Cells carry a trait $z = (x, y, \theta)$: viability $x$, fecundity $y$ and plasticity $\theta$, with $(x, y) \in \Omega = \{C(x, y) \le K\} \subset [0,1]^2$ (a constraint between traits, given by a regular function $C : \mathbb{R}^2 \to \mathbb{R}$ and a constant $K > 0$) and $\theta \in [0,1]$, so $z \in D = \Omega \times [0,1]$. The density $n(t, z) \ge 0$ solves

$$\partial_t n + \nabla \cdot \big(V n - A(\theta)\nabla n\big) = \big(r(z) - d(z)\rho(t)\big) n, \qquad \rho(t) = \int_D n(t, z)\,dz,$$

with zero-flux boundary condition $(V n - A(\theta)\nabla n)\cdot \mathbf{n} = 0$ on $\partial D$, where $\mathbf{n}$ is the outward unit normal, and $n(0, \cdot) = n_0$. Here $\rho(t)$ is the total population, $A(\theta) = \mathrm{diag}(a_{11}(\theta), a_{22}(\theta), a_{33})$ models non-genetic epimutations (strictly positive, $a_{11}, a_{22}$ non-decreasing in $\theta$), $V(t, z)$ is a continuously differentiable stress-induced drift, and $0 < r_- \le r(z) \le r_+$, $0 < d_- \le d(z) \le d_+$.

**Weak solution.** For $T > 0$ let $X_T = C([0,T]; L^2(D)) \cap L^2(0,T; H^1(D)) \cap H^1(0,T; H^1(D)')$, where $H^1(D)'$ is the dual space of $H^1(D)$ and $\langle \cdot, \cdot \rangle$ is the duality product. A function $n \in X_T$ is a weak solution on $[0,T]$ if, for every $\varphi \in X_T$ and every $t \in [0,T]$,

$$(n(t), \varphi(t))_{L^2(D)} = (n_0, \varphi(0))_{L^2(D)} + \int_0^t \big(\langle Q[n](s), \varphi(s)\rangle + \langle \partial_s \varphi(s), n(s)\rangle\big)\,ds,$$

with $\langle Q[n], \varphi\rangle = \int_D \big(-A\nabla n \cdot \nabla\varphi + V n \cdot \nabla\varphi + (r(z) - \rho\, d(z)) n \varphi\big)\,dz$. It is global if it is a weak solution on $[0,T]$ for every $T > 0$.

**Theorem.** For every non-negative $n_0 \in L^p(D)$ with $p > 2$, the problem has a unique global non-negative weak solution

$$n \in C([0,T]; L^2(D)) \cap L^2(0,T; H^1(D)) \cap H^1(0,T; H^1(D)')$$

for every $T > 0$.

## Depends on

None.

## Proof depends on

- [Discrete mass bounds for the plasticity model](discrete-mass-bounds-for-the-plasticity-model.md)
- [Gronwall inequality in integral form](../../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/gronwall-inequality/gronwall-inequality-integral-form.md)

## Remarks

The source's claims beyond the statement above. The source's simulations show the capacity of the model to exhibit divergence of traits, which it interprets as a physiological step towards multicellularity and as a possible representation of bet hedging in cancer cell populations (Abstract).

## Sources

- F. E. Alvarez, J. A. Carrillo, J. Clairambault, *Evolution of a structured cell population endowed with plasticity of traits under constraints on and between the traits*, J. Math. Biol. 85 (2022), 64 (Section 2 (The model: problem (1)–(3), hypotheses (H1)–(H4), variational formulation (4)), Theorem 1). <https://doi.org/10.1007/s00285-022-01820-5> (PMCID: PMC9636305)
