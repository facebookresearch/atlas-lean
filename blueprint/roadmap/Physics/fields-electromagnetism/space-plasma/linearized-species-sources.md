# First-order charge and current about a resting plasma

An electron density perturbation changes charge at first order. At a resting equilibrium it does not multiply the first-order velocity in the linear current: that product is second order.

**Model inputs.** Use SI units, with time `$t\in\mathbb R$` in s and position `$x\in\mathbb R^3$` in m; `$\partial_t$` is the partial derivative in `$t$` at fixed `$x$`, and `$\nabla\cdot$` is the divergence in `$x$` at fixed `$t$`. In the formal statement, position is real Euclidean three-space, divergence is the sum of the three diagonal spatial derivatives, and SI units are conventions rather than dimensional types. Let electrons have charge `$-e$` with `$e>0$`, in C. Take a fixed, uniform background with charge density `$+en_0$`, a constant `$n_0>0$` in m`$^{-3}$`, and zero current. At equilibrium the electron density is `$n_0$` and the bulk velocity is zero. For smooth (infinitely differentiable) perturbations `$n_1:\mathbb R\times\mathbb R^3\to\mathbb R$`, in m`$^{-3}$`, and `$u_1:\mathbb R\times\mathbb R^3\to\mathbb R^3$`, in m s`$^{-1}$`, write

$$
n(\eta)=n_0+\eta\,n_1,\qquad v(\eta)=\eta\,u_1,
$$

where `$\eta\in\mathbb R$` is a dimensionless amplitude. Here `$n(\eta)$` and `$v(\eta)$` are polynomial extensions. These describe an electron density with its bulk velocity only where `$n(\eta)>0$`: a density is never negative, and where it is zero the bulk velocity is undefined. The physical bulk velocity is `$u(\eta)=v(\eta)$` only with a proof that `$n(\eta)>0$`. Using the species charge and particle flux `$n(\eta)v(\eta)$`, the net charge density, in C m`$^{-3}$`, and current density, in A m`$^{-2}$`, are

$$
\rho(\eta)=en_0-e\,n(\eta),\qquad J(\eta)=-e\,n(\eta)\,v(\eta).
$$

Their polynomial extensions satisfy, pointwise,

$$
\rho(\eta)=-e\eta n_1,\qquad
J(\eta)=-en_0\eta u_1-e\eta^2n_1u_1.
$$

At equilibrium, both net charge density and current density vanish.

For a quantity that is a polynomial in `$\eta$` at each `$(t,x)$`, its first-order coefficient, written with subscript `$1$`, is its coefficient of `$\eta$`, that is its derivative in `$\eta$` at `$\eta=0$`, taken pointwise. The formal statement also asserts existence of these amplitude derivatives.

**Charge and current.** The coefficients of `$\eta$` in the net charge density and current density are

$$
\rho_1=-e\,n_1,\qquad J_1=-e\,n_0\,u_1.
$$

Neutrality of the equilibrium does not impose `$n_1=0$` on every perturbation.

**Continuity.** If the electrons satisfy the source-free number balance `$\partial_t n+\nabla\cdot(nu)=0$` to first order in `$\eta$`, its linearization is `$\partial_t n_1+n_0\nabla\cdot u_1=0$`. Here “to first order” means that the derivative in `$\eta$` at `$\eta=0$` of the polynomial-extension residual `$\partial_t n(\eta)+\nabla\cdot(n(\eta)v(\eta))$` exists and is zero at every `$(t,x)$`. Hence `$\partial_t\rho_1+\nabla\cdot J_1=0$`.

## Sources

- MIT OpenCourseWare, *22.611J Introduction to Plasma Physics I*, Fall 2003, [Chapter 4 lecture notes, “Fluid Description of Plasma”](https://ocw.mit.edu/courses/22-611j-introduction-to-plasma-physics-i-fall-2003/05a1bba54c1ba9ff2208355d70120ce0_chap4.pdf#page=12), §4.6, p. 75 (PDF page 12): Eqs. (4.77)–(4.78), $\rho_q=q_en_e+q_in_i$ and $\mathbf j=q_en_e\mathbf v_e+q_in_i\mathbf v_i$, for the charge and current densities of electrons and one ion species, taken here with $q_e=-e$, $q_in_i=en_0$ and $\mathbf v_i=0$ for the fixed background, before the quasi-neutrality step (4.79); Eq. (4.73) for the continuity equation of each species.
- Richard Fitzpatrick, *Plasma Physics*, online lecture notes (HTML edition dated 2016-01-23), [Moments of Distribution Function](https://farside.ph.utexas.edu/teaching/plasma/Plasma/node45.html), Eqs. (4.5)–(4.6) for the number density $n_s$ and particle flux $n_s\mathbf V_s$ of species $s$, and Eqs. (4.7)–(4.8), $\rho=\sum_s e_s n_s$ and $\mathbf j=\sum_s e_s n_s\mathbf V_s$, for the charge and current densities, with $e_s$ the species charge.
- Fitzpatrick, [Moments of Kinetic Equation](https://farside.ph.utexas.edu/teaching/plasma/Plasma/node47.html), Eq. (4.36), $\partial n_s/\partial t+\nabla\cdot(n_s\mathbf V_s)=0$, for the source-free continuity equation of a species.
- Fitzpatrick, [Plane Waves in Homogeneous Plasmas](https://farside.ph.utexas.edu/teaching/plasma/Plasma/node63.html), opening paragraph, for linearization as expansion in powers of the wave amplitude, neglecting terms of order higher than one, about a homogeneous, magnetized, quasi-neutral electron–ion equilibrium in which the mean velocities of both species are zero and the equilibrium current vanishes. The fixed-background specialization in the statement follows by substituting the charge and flux definitions in the continuity equation and keeping the coefficient of the amplitude.
