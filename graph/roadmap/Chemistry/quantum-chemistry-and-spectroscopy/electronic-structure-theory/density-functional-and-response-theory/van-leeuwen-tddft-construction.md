# van Leeuwen TDDFT Construction Theorem

A time-analytic density produced by one interacting system can be reproduced in a second system with any other interaction by a potential that is unique up to a time-dependent constant, provided the second initial state matches the density and its first time derivative and the constructed Taylor series converges.

System 1 has Hamiltonian $\hat H(t)=\hat T+\hat W+\sum_iv(\mathbf r_i,t)$, initial state $\Psi_0$ at $t_0$, and density $n(\mathbf r,t)$; system 2 has $\hat H'(t)=\hat T+\hat W'+\sum_iv'(\mathbf r_i,t)$ with a possibly different interaction $\hat W'$ (including $\hat W'=0$) and initial state $\Psi'_0$, both with $N$ electrons. Assume $v$ and $n$ are real-analytic in $t$ at $t_0$, that $\Psi'_0$ satisfies $n'(\mathbf r,t_0)=n(\mathbf r,t_0)=:n_0(\mathbf r)$ and $\partial_tn'(\mathbf r,t_0)=\partial_tn(\mathbf r,t_0)$, that $n_0>0$, and that for every right-hand side $f$ in the relevant function class with $\int f\,d\mathbf r=0$ the equation $\nabla\cdot(n_0\nabla u)=f$ has a solution $u$, unique up to an additive constant (for instance on a bounded domain with Neumann conditions). Write the exact equation of motion

$$
\partial_t^2n(\mathbf r,t)=\nabla\cdot\big(n(\mathbf r,t)\nabla v(\mathbf r,t)\big)+q(\mathbf r,t),
$$

where $q(\mathbf r,t)=-\langle\Psi(t)|[[\hat n(\mathbf r),\hat T],\hat T+\hat W]|\Psi(t)\rangle$ depends only on the state, and let $q'$ be the analogous quantity for system 2.

**Theorem.** (a) There is exactly one formal power series $v'(\mathbf r,t)=\sum_{k\ge0}v'_k(\mathbf r)(t-t_0)^k$, modulo adding a power series in $t$ alone, such that the density of system 2 driven by $v'$ agrees with $n$ to all orders in $t-t_0$. (b) If this series has a positive radius of convergence and the associated evolution of system 2 is analytic in $t$, then $n'(\mathbf r,t)=n(\mathbf r,t)$ on the common interval of convergence, and $v'$ is unique there up to a function of $t$ alone. (c) Taking $\hat W'=0$ and $\Psi'_0$ a Slater determinant with the stated initial data gives time-dependent Kohn-Sham $v$-representability of $n$ under the same convergence hypothesis.

## Context

This result supplies the existence half of time-dependent Kohn-Sham theory, complementing the uniqueness statement of Runge and Gross. The convergence of the constructed series is an explicit hypothesis here; it was not established in the original argument.

## Depends on

None.

## Proof depends on

- [Runge-Gross Theorem](runge-gross-theorem.md)

## Expansion

Expand $n$, $v'$, $\Psi'(t)$ and $q'$ in Taylor series at $t_0$ and insert into the system-2 equation of motion with $n'$ replaced by $n$. At order $k$ the only unknown is $v'_k$, which appears in $\nabla\cdot(n_0\nabla v'_k)$; all other terms involve $v'_l$ with $l<k$ and the Taylor coefficients of $\Psi'$ that those lower coefficients already determine through the Schrödinger equation. The right side has zero integral because particle number is conserved, so the Sturm-Liouville hypothesis gives $v'_k$ uniquely up to a constant; the initial-derivative condition fixes the two lowest density orders. Uniqueness on the convergence interval follows from the Runge-Gross argument applied within system 2. Prerequisites are the Sturm-Liouville solvability theory for $\nabla\cdot(n_0\nabla u)=f$, the commutator expression for $q$, and analytic dependence of the many-body evolution on an analytic potential.

## Sources

- R. van Leeuwen, Mapping from densities to potentials in time-dependent density-functional theory, Phys. Rev. Lett. 82 (1999) 3863-3866. [doi:10.1103/PhysRevLett.82.3863](https://doi.org/10.1103/PhysRevLett.82.3863)
