# L1 contraction of contact relaxation

This page concerns the relaxation of social contacts within one compartment of a kinetic SEIR model, which a Fokker–Planck equation in the number of contacts describes. It asks how the $L^1$ norm and the sign of its solutions evolve in time.

**Setting.** For each compartment $J \in \{S, E, I, R\}$ (susceptible, exposed, infected, recovered), $f_J(\mathbf{z}, x, t)$ is the density of individuals with $x \ge 0$ social contacts at time $t \ge 0$, where $\mathbf{z}$ collects uncertain social parameters. We write $\partial_t$ and $\partial_x$ for the partial derivatives with respect to $t$ and $x$, $\mathbb{R}_+ = [0, \infty)$, and $L^1(\mathbb{R}_+)$ for the space of functions $h$ of $x$ with $\int_0^\infty |h|\, dx < \infty$. Contact behavior relaxes through the Fokker–Planck operator

$$Q_J(f_J) = \partial_x\Big[A_J(\mathbf{z},x) f_J + \partial_x\big(B_J(\mathbf{z},x) f_J\big)\Big], \qquad A_J = \frac{\mu}{2\delta}x^{1-\alpha(\delta)}\Big[\Big(\frac{x}{m_J}\Big)^{\delta} - 1\Big], \quad B_J = \frac{\sigma^2}{2}x^{2-\alpha(\delta)},$$

with no-flux boundary conditions at $x = 0$. Here $\mu > 0$ is a constant that bounds the size of an elementary change in the number of contacts, $\sigma^2 > 0$ is the variance scale of the random part of that change, $\delta = \delta(\mathbf{z}) \in [-1, 1]$ shapes the tail of the equilibrium contact distribution, $\alpha(\delta) = (1 + \delta)/2$, and $m_J = \int_0^\infty x f_J\, dx \big/ \int_0^\infty f_J\, dx$ is the mean number of contacts in compartment $J$. The operator conserves mass. The initial datum is $f_J^0 = f_J(\mathbf{z}, x, 0)$.

**Theorem.** If $f_J^0 \in L^1(\mathbb{R}_+)$ for all $\mathbf{z}$, the solution of $\partial_t f_J = Q_J(f_J)$ has $\int_0^\infty |f_J|\, dx$ nonincreasing in $t$; consequently nonnegative initial data remain nonnegative.

## Depends on

None.

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. The contact dynamics conserves mass, and in the quasi-invariant limit the mean number of contacts $m_J$ is conserved when $\delta(\mathbf z)\in\{-1,1\}$ (Remark 2.1). In the controlled model, a selection function $S(x)$ with superlogarithmic growth forces a slim-tailed equilibrium contact distribution even when $\delta<0$ (Remark 3.1).

## Sources

- Jonathan Franceschi, Andrea Medaglia, Mattia Zanella, "On the optimal control of kinetic epidemic models with uncertain social features", Optimal Control Applications and Methods 45 (2024), 494–522, <https://doi.org/10.1002/oca.3029>. Published version of arXiv:2210.09201, cited next; locators there refer to the arXiv version.
- Jonathan Franceschi, Andrea Medaglia, Mattia Zanella, "On the optimal control of kinetic epidemic models with uncertain social features", arXiv (2022). Section 2.2 (Fokker–Planck operator), Proposition 2.3, Corollary 2.4, Remarks 2.1 and 3.1. <https://doi.org/10.48550/arXiv.2210.09201>
