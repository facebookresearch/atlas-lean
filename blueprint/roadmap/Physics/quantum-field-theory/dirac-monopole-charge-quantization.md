# Dirac quantization of magnetic charge

Quantum mechanics of an electric charge $e$ in the field of a magnetic monopole $g$ is consistent only if $eg/\hbar$ is a half-integer multiple: wave functions on the two halves of space can be glued by a single-valued phase exactly when $2eg/\hbar \in \mathbb{Z}$, in the units fixed below.

Let $e, g \in \mathbb{R}$ and $\hbar > 0$. On $X = \mathbb{R}^3 \setminus \{0\}$ consider the monopole field $B = g\, \hat r / r^2$, whose flux through every sphere about the origin is $4\pi g$, and the charged-particle Hamiltonian $H = |p - eA|^2/(2m)$ with $p = -i\hbar\nabla$, as in [the charged-particle Lagrangian](../classical-mechanics/hamiltonian-and-lagrangian-mechanics/lorentz-force-from-a-charged-particle-lagrangian.md). In spherical coordinates let

$$
A_N = \frac{g(1 - \cos\theta)}{r \sin\theta}\, \hat\varphi \ \text{ on } U_N = X \setminus \{\theta = \pi\}, \qquad A_S = -\frac{g(1 + \cos\theta)}{r \sin\theta}\, \hat\varphi \ \text{ on } U_S = X \setminus \{\theta = 0\} .
$$

1. $A_N$ and $A_S$ are smooth on $U_N$ and $U_S$, $\nabla \times A_N = B$ on $U_N$ and $\nabla \times A_S = B$ on $U_S$, and on $U_N \cap U_S$, $A_N - A_S = \nabla(2g\varphi)$.
2. No smooth vector field $A$ on all of $X$ has $\nabla \times A = B$ unless $g = 0$.
3. The gauge transformation relating the two patches multiplies wave functions by $e^{2ieg\varphi/\hbar}$. This is a smooth single-valued function on $U_N \cap U_S$ if and only if $2eg/\hbar \in \mathbb{Z}$.
4. Equivalently: there is a Hermitian line bundle over $X$ with a unitary connection whose curvature two-form is $-i(e/\hbar)$ times the flux form of $B$ (the connection $d - i(e/\hbar)A$ of the coupling above, with $A = A_N$ on $U_N$ and $A = A_S$ on $U_S$) if and only if $(e/\hbar) \cdot 4\pi g \in 2\pi\mathbb{Z}$, and then the first Chern number over a sphere about the origin, $\frac{i}{2\pi}\int_{S^2}$ of the curvature, is $2eg/\hbar$.

If a single monopole of charge $g \neq 0$ exists, part 3 forces every electric charge to be an integer multiple of $\hbar/(2g)$. The unit conventions matter: with $B = g\hat r/r^2$ and the coupling $eA$ above, the condition is $eg = n\hbar/2$; in Gaussian units with $B = g\hat r/r^2$ and coupling $eA/c$ it reads $eg = n\hbar c/2$.

## Depends on

- [Lagrangian and Hamiltonian of a charged particle in an electromagnetic field](../classical-mechanics/hamiltonian-and-lagrangian-mechanics/lorentz-force-from-a-charged-particle-lagrangian.md): the minimal-coupling Hamiltonian and its gauge transformations

## Proof depends on

- [Lagrangian and Hamiltonian of a charged particle in an electromagnetic field](../classical-mechanics/hamiltonian-and-lagrangian-mechanics/lorentz-force-from-a-charged-particle-lagrangian.md): the gauge transformation law $A \mapsto A + \nabla\lambda$, which quantum mechanically multiplies wave functions by $e^{ie\lambda/\hbar}$

## Expansion

This node is to be broken down. Prerequisites a good expansion adds as pages: the curl of the two Dirac potentials in spherical coordinates; Stokes' theorem on a sphere minus a cap, which gives part 2 because a global $A$ would make the flux $\int_{S^2} B \cdot dS$ vanish; the quantum gauge transformation $\psi \mapsto e^{ie\lambda/\hbar}\psi$ for the minimal-coupling Hamiltonian; and, for part 4, Hermitian line bundles defined by transition functions on a two-set cover, the curvature of a connection, and the integrality of the first Chern number of a line bundle over $S^2$. Part 3 itself is the observation that $e^{i c\varphi}$ is single-valued on the circle exactly when $c \in \mathbb{Z}$.

## Sources

- P. A. M. Dirac, "Quantised singularities in the electromagnetic field", *Proceedings of the Royal Society of London A* 133 (1931), 60–72. [doi:10.1098/rspa.1931.0130](https://doi.org/10.1098/rspa.1931.0130)
- T. T. Wu and C. N. Yang, "Concept of nonintegrable phase factors and global formulation of gauge fields", *Physical Review D* 12 (1975), 3845–3857. [doi:10.1103/PhysRevD.12.3845](https://doi.org/10.1103/PhysRevD.12.3845)
- L. Susskind and A. Friedman, *Special Relativity and Classical Field Theory: The Theoretical Minimum*, Basic Books, New York, 2017, ISBN 978-0-465-09334-2, Appendix A (magnetic monopoles and the Dirac string). [publisher series page](https://www.hachettebookgroup.com/series/the-theoretical-minimum/)
