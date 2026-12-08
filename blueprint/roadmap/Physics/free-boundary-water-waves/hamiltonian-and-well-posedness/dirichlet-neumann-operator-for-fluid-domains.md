# Dirichlet–Neumann operator for a free-surface fluid domain

The Dirichlet–Neumann operator $G(\eta)$ maps the trace $\psi(x) = \Phi(x, \eta(x))$ of the harmonic velocity potential on the free surface to its scaled outward normal flux, reducing the bulk Laplace problem to an operator on the boundary.

Let $d \ge 1$, let $O \subseteq \mathbb{R}^d \times \mathbb{R}$ be a connected open fluid container (such as infinite depth $\mathbb{R}^d \times \mathbb{R}$, flat bottom $\mathbb{R}^d \times (-h, \infty)$, or variable bottom $y > b(x)$), and let $\eta \in W^{1,\infty}(\mathbb{R}^d)$ satisfy the uniform strip separation condition $\{(x, y) : \eta(x) - h_{\min} < y < \eta(x)\} \subset \Omega_\eta := \{(x, y) \in O : y < \eta(x)\}$ for some $h_{\min} > 0$. Given a surface potential trace $\psi$ in the homogeneous Sobolev space $\dot{H}^{1/2}(\mathbb{R}^d)$ (or $H^s(\mathbb{R}^d)$ with $s \ge 1$), let $\Phi$ be the unique variational solution of

$$
\Delta_{x,y} \Phi = 0 \quad \text{in } \Omega_\eta, \qquad \Phi|_{y=\eta(x)} = \psi, \qquad \partial_{\mathbf{n}_b} \Phi|_{\partial O} = 0
$$

with $\nabla_{x,y} \Phi \in L^2(\Omega_\eta)$. The **Dirichlet–Neumann operator** $G(\eta)$ associated with $\eta$ is defined by

$$
G(\eta)\psi(x) := \left. \left( \partial_y \Phi - \nabla_x \eta \cdot \nabla_x \Phi \right) \right|_{y = \eta(x)} = \sqrt{1 + |\nabla_x \eta(x)|^2} \left. \frac{\partial \Phi}{\partial \mathbf{n}} \right|_{y = \eta(x)},
$$

where $\mathbf{n} = (-\nabla_x \eta, 1) / \sqrt{1 + |\nabla_x \eta|^2}$ is the upward unit normal to the free surface.

## Remarks

By Green's first identity, $G(\eta)$ is symmetric and positive semidefinite on its domain in $L^2(\mathbb{R}^d)$, with $\int_{\mathbb{R}^d} \psi \, G(\eta)\psi \, dx = \int_{\Omega_\eta} |\nabla_{x,y}\Phi|^2 \, dx \, dy \ge 0$. At the flat equilibrium $\eta \equiv 0$ over a flat bottom $y = -h$ (or infinite depth), $G(0)$ is the Fourier multiplier with symbol $|k|\tanh(h|k|)$ (or $|k|$), matching the linearized dispersion relation $\omega^2 = g|k|\tanh(h|k|)$ (Lannes 2013, Chapter 3).

## Depends on

- [Irrotational free-boundary Euler water-wave system](incompressible-euler-free-boundary-water-waves.md)
- [Dispersion relation from the linearized free-surface conditions](../../../EarthScience/geophysical-fluid-dynamics/dispersion-of-surface-gravity-waves/dispersion-from-surface-conditions.md)

## Proof depends on

None.

## Sources

- W. Craig and C. Sulem, *Numerical simulation of gravity waves*, J. Comput. Phys. 108(1) (1993), 73–83, Section 2, [DOI:10.1006/jcph.1993.1164](https://doi.org/10.1006/jcph.1993.1164).
- D. Lannes, *The Water Waves Problem: Mathematical Analysis and Asymptotics*, Mathematical Surveys and Monographs 188, AMS (2013), Chapter 3, Sections 3.1–3.2, [DOI:10.1090/surv/188](https://doi.org/10.1090/surv/188).
