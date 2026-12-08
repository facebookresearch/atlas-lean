# Shape derivative and Taylor expansion of the Dirichlet–Neumann operator

The Fréchet derivative of $G(\eta)\psi$ with respect to the surface profile $\eta$ takes an exact commutator-transport form in the surface velocity components $(V, B)$, and for small surface slope $G(\eta)$ expands into a convergent homogeneous Taylor series.

**Theorem (Craig–Sulem; Lannes).** Let $d \ge 1$, $s > 1 + d/2$, and let $\eta \in H^s(\mathbb{R}^d)$ satisfy the uniform strip separation condition over a flat bottom $y = -h$ (or infinite depth). For $\psi \in \dot{H}^s(\mathbb{R}^d)$, define the vertical and horizontal velocity traces on the free surface by

$$
B := \frac{G(\eta)\psi + \nabla_x \eta \cdot \nabla_x \psi}{1 + |\nabla_x \eta|^2} = \left.\partial_y \Phi\right|_{y=\eta}, \qquad V := \nabla_x \psi - B \nabla_x \eta = \left.\nabla_x \Phi\right|_{y=\eta}.
$$

1. **Exact shape derivative:** The map $\eta \mapsto G(\eta)\psi$ is Fréchet differentiable, and for any smooth perturbation $\delta\eta$,

$$
d_\eta G(\eta)\psi \cdot \delta\eta = -G(\eta)(B \, \delta\eta) - \nabla_x \cdot (V \, \delta\eta).
$$

2. **Homogeneous Taylor expansion:** There exists $\delta_0 > 0$ (depending on $d$, $s$, and $h_{\min}$) such that whenever $\|\eta\|_{W^{1,\infty}} < \delta_0$ (with $\eta \in H^s$), $G(\eta)$ admits a norm-convergent expansion $G(\eta) = \sum_{j=0}^\infty G_j(\eta)$ into bounded operators homogeneous of degree $j$ in $\eta$, with leading terms in infinite depth ($G_0 = |D|$) given by

$$
G_1(\eta)\psi = -|D|(\eta |D|\psi) - \nabla_x \cdot (\eta \nabla_x \psi),
$$

$$
G_2(\eta)\psi = |D|(\eta |D|(\eta |D|\psi)) - \frac{1}{2}|D|^2(\eta^2 |D|\psi) - \frac{1}{2}|D|(\eta^2 |D|^2 \psi).
$$

Note that for any constant vertical shift $\eta \equiv c$, both $G_1(c) = 0$ and $G_2(c) = 0$, reflecting translation invariance in infinite depth.

## Depends on

- [Dirichlet–Neumann operator for a free-surface fluid domain](dirichlet-neumann-operator-for-fluid-domains.md)

## Proof depends on

- [Dirichlet–Neumann operator for a free-surface fluid domain](dirichlet-neumann-operator-for-fluid-domains.md)

## Sources

- D. Lannes, *The Water Waves Problem: Mathematical Analysis and Asymptotics*, AMS (2013), Chapter 3, Section 3.3, [DOI:10.1090/surv/188](https://doi.org/10.1090/surv/188).
- W. Craig and C. Sulem, *Numerical simulation of gravity waves*, J. Comput. Phys. 108(1) (1993), 73–83, Section 3, Eqs. (3.7)–(3.11), [DOI:10.1006/jcph.1993.1164](https://doi.org/10.1006/jcph.1993.1164).
