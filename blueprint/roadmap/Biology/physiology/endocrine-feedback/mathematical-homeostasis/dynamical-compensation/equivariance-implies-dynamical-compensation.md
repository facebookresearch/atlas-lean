# Equivariance implies dynamical compensation

A family of state transformations that carries the reference system's vector field, output map and initial state to those of each parameter value certifies dynamical compensation: the transformed trajectory of the reference system is the trajectory for that parameter, with the same output.

**Setting.** Let a parametrized initialized family $\dot x=f(x,u,p)$, $y=h(x,u,p)$, $x(0)=\xi_p$ on $X\subseteq\mathbb R^n$ be as in [dynamical compensation](dynamical-compensation.md), with unique solutions for every piecewise continuous input. Fix a reference parameter, written $1\in P$, and write $f(x,u)=f(x,u,1)$, $h(x,u)=h(x,u,1)$ and $\xi=\xi_1$. A family of differentiable maps $\rho_p:X\to X$ ($p\in P$) is an **equivariance family** if, for all $x\in X$, $u\in U$ and $p\in P$,

$$f\bigl(\rho_p(x),u,p\bigr)=(\rho_p)_*(x)\,f(x,u),\qquad h\bigl(\rho_p(x),u,p\bigr)=h(x,u),\qquad \rho_p(\xi)=\xi_p,$$

where $(\rho_p)_*$ is the Jacobian matrix of $\rho_p$.

**Statement.** If an equivariance family exists, the family has dynamical compensation with respect to $p$ ($P$-invariance).

## Context

The first condition is a first-order quasilinear partial differential equation for $\rho_p$, to be solved subject to the two algebraic conditions; finding one solution is a certificate, analogous to a Lyapunov function, that avoids checking all time-varying inputs. The source also proves a converse: for real-analytic systems that are accessible and observable for each parameter, dynamical compensation implies that an equivariance family exists. Equivariances of the hormone–functional-mass circuits are the [scalings](dynamical-compensation-of-hormone-functional-mass-circuits.md) behind their dynamical compensation.

## Depends on

- [Dynamical compensation](dynamical-compensation.md)

## Proof depends on

- [Dynamical compensation](dynamical-compensation.md)

## Expansion

Fix $p$ and an input $u$, let $x(t)=\varphi(t,\xi,u,1)$ and $z(t)=\rho_p(x(t))$. By the chain rule and the first condition, $\dot z(t)=(\rho_p)_*(x(t))f(x(t),u(t))=f(z(t),u(t),p)$, and $z(0)=\rho_p(\xi)=\xi_p$, so by uniqueness $z(t)=\varphi(t,\xi_p,u,p)$. By the second condition, $\psi(t,\xi_p,u,p)=h(z(t),u(t),p)=h(x(t),u(t))=\psi(t,\xi,u,1)$. Since $p$ was arbitrary, all outputs coincide with the reference output.

## Sources

- E. D. Sontag, "Dynamic compensation, parameter identifiability, and equivariances", *PLOS Computational Biology* 13(4) (2017) e1005447, <https://doi.org/10.1371/journal.pcbi.1005447>; open-access published text read at <https://pmc.ncbi.nlm.nih.gov/articles/PMC5398758/>: Results, "Equivariances", Definition 1 (Eqs (5a)–(5c)), Proposition 1 and the following discussion, and Proposition 2 (the converse under irreducibility and analyticity); Methods, "Proof of Proposition 1"; displays read in the article's MathML.
