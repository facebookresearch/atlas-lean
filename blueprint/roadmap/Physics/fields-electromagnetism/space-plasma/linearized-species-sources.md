# First-order charge and current about a resting plasma

About a neutral equilibrium of electrons at rest, an electron density perturbation changes the charge at first order, while the first-order current comes from the velocity perturbation alone. The first-order charge and current are fixed by the species definitions; first-order charge continuity needs the electron number balance at first order as a further hypothesis.

**Model inputs.** Use SI units. Let $\Omega\subseteq\mathbb R\times\mathbb R^3$ be open, with points $(t,x)$, time $t$ in s and position $x$ in m; $\partial_t$ is the partial derivative in $t$ at fixed $x$, and $\nabla\cdot$ is the divergence in $x$ at fixed $t$. Electrons have charge $-e$, where $e>0$ is in C. A fixed background has uniform charge density $+en_0$, with a constant $n_0>0$ in m$^{-3}$, and zero current. Let $n_1:\Omega\to\mathbb R$ (in m$^{-3}$) and $u_1:\Omega\to\mathbb R^3$ (in m s$^{-1}$) be continuously differentiable. For a dimensionless amplitude $\eta\in\mathbb R$, the electron density and bulk velocity are the functions on $\Omega$

$$
n(\eta)=n_0+\eta\,n_1,\qquad u(\eta)=\eta\,u_1 ,
$$

so at $\eta=0$ the electrons have uniform density $n_0$ and are at rest. These describe an electron density with its bulk velocity only where $n(\eta)>0$: a density is never negative, and where it is zero the bulk velocity is undefined. With the species charge density and current of the velocity moments, the net charge density $\rho(\eta)$ (in C m$^{-3}$) and current density $J(\eta)$ (in A m$^{-2}$) are

$$
\rho(\eta)=en_0-e\,n(\eta),\qquad J(\eta)=-e\,n(\eta)\,u(\eta).
$$

At $\eta=0$ both vanish: the equilibrium is neutral and carries no current. For a quantity $Q(\eta)$ that is a polynomial in $\eta$ at each point of $\Omega$, its first-order coefficient is $Q_1=\partial_\eta Q(\eta)\big|_{\eta=0}$, taken pointwise, which is its coefficient of $\eta$; this agrees with the names $n_1$ and $u_1$.

**Charge and current.** On $\Omega$,

$$
\rho_1=-e\,n_1,\qquad J_1=-e\,n_0\,u_1 .
$$

These hold whatever equation the electrons obey. Neutrality of the equilibrium imposes no condition on $n_1$, so $\rho_1$ need not vanish.

**Continuity.** The first-order coefficient of the source-free electron number balance $\partial_t n(\eta)+\nabla\cdot\big(n(\eta)\,u(\eta)\big)$ is $\partial_t n_1+n_0\nabla\cdot u_1$. If the number balance holds at first order, that is $\partial_t n_1+n_0\nabla\cdot u_1=0$ on $\Omega$, then $\partial_t\rho_1+\nabla\cdot J_1=0$ on $\Omega$.

## Depends on

- [Velocity moments of a plasma species](species-velocity-moments.md)

## Proof depends on

- [Velocity moments of a plasma species](species-velocity-moments.md)

## Expansion

The identities in this section are derived here from the definitions above by substitution and the product rule; the cited sources do not state them, and they are not part of the statement.

In the species definitions, the electrons have charge $q=-e$, so their charge density is $-en(\eta)$ and their current density is $-e$ times their particle flux $n(\eta)u(\eta)$; the background adds $en_0$ to the charge and nothing to the current. The equilibrium charges cancel, and for every $\eta\in\mathbb R$

$$
\rho(\eta)=-e\eta\,n_1,\qquad J(\eta)=-e\eta\,n_0u_1-e\eta^2\,n_1u_1 ,
$$

so the product $n_1u_1$ of the two perturbations enters the current only at second order. Since $n_0$ is constant, the number-balance residual $R(\eta)=\partial_t n(\eta)+\nabla\cdot\big(n(\eta)\,u(\eta)\big)$ is

$$
R(\eta)=\eta\,\big(\partial_t n_1+n_0\nabla\cdot u_1\big)+\eta^2\,\nabla\cdot(n_1u_1),
$$

and since $\partial_t(en_0)=0$, $\partial_t\rho(\eta)+\nabla\cdot J(\eta)=-e\,R(\eta)$. Taking coefficients of $\eta$ gives the statement: $R_1=\partial_t n_1+n_0\nabla\cdot u_1$ and $\partial_t\rho_1+\nabla\cdot J_1=-e\,R_1$. When $R_1=0$, the charge residual at amplitude $\eta$ is $-e\eta^2\,\nabla\cdot(n_1u_1)$, which need not vanish. Number balance holding exactly for two distinct nonzero values of $\eta$ would force both $R_1=0$ and $\nabla\cdot(n_1u_1)=0$; first-order balance asks only the first. The continuity of $n_1$, $u_1$ and their first derivatives makes every derivative here a classical one. Since $n_0>0$, at each point of $\Omega$ the density $n(\eta)$ is positive for all sufficiently small $|\eta|$; no bound uniform over $\Omega$ is assumed.

The zero equilibrium velocity matters. With a constant background flow $u_0\neq 0$, that is $u(\eta)=u_0+\eta\,u_1$, the first-order current is $J_1=-e\,(n_0u_1+n_1u_0)$. For instance $n_1=B\cos(x_1/L)$ with $B\neq0$ in m$^{-3}$ and a length $L>0$, $u_1=0$ and $u_0=(U,0,0)$ with $U\neq0$ give $J_1=-eBU\cos(x_1/L)\,(1,0,0)$, which is not $-en_0u_1=0$.

A nontrivial check. Fix $A\neq 0$ in m$^{-3}$, $k\neq 0$ in m$^{-1}$ and $\omega\neq 0$ in s$^{-1}$, put $\theta=kx_1-\omega t$ on $\Omega=\mathbb R\times\mathbb R^3$, and take

$$
n_1=A\cos\theta,\qquad u_1=\frac{\omega A}{k\,n_0}\cos\theta\,(1,0,0).
$$

Then $\partial_t n_1=\omega A\sin\theta$ and $n_0\nabla\cdot u_1=-\omega A\sin\theta$, so the number balance holds at first order. Here $\rho_1=-eA\cos\theta$ is not identically zero, $J_1=-e(\omega A/k)\cos\theta\,(1,0,0)$, and $\partial_t\rho_1+\nabla\cdot J_1=-e\omega A\sin\theta+e\omega A\sin\theta=0$. But $n_1u_1=(\omega A^2/(kn_0))\cos^2\theta\,(1,0,0)$ has divergence $-(\omega A^2/n_0)\sin 2\theta$, so the charge residual at amplitude $\eta$ is $e\eta^2(\omega A^2/n_0)\sin 2\theta$, not identically zero for $\eta\neq0$. These functions only illustrate the identities; no equation of motion is imposed on them.

## Sources

- Richard Fitzpatrick, *Plasma Physics*, online lecture notes (HTML edition dated 2016-01-23), [Moments of Distribution Function](https://farside.ph.utexas.edu/teaching/plasma/Plasma/node45.html), Eqs. (4.5)–(4.6) for the number density $n_s$ and particle flux $n_s\mathbf V_s$ of species $s$, and Eqs. (4.7)–(4.8), $\rho=\sum_s e_s n_s$ and $\mathbf j=\sum_s e_s n_s\mathbf V_s$, for the charge and current densities, with $e_s$ the species charge.
- Fitzpatrick, [Moments of Kinetic Equation](https://farside.ph.utexas.edu/teaching/plasma/Plasma/node47.html), Eq. (4.36), $\partial n_s/\partial t+\nabla\cdot(n_s\mathbf V_s)=0$, for the source-free continuity equation of a species.
- Fitzpatrick, [Plane Waves in Homogeneous Plasmas](https://farside.ph.utexas.edu/teaching/plasma/Plasma/node63.html), opening paragraph, for linearization as expansion in powers of the wave amplitude, neglecting terms of order higher than one, about a homogeneous, magnetized, quasi-neutral electron–ion equilibrium in which the mean velocities of both species are zero and the equilibrium current vanishes. The fixed-background specialization in the statement follows by substituting the charge and flux definitions in the continuity equation and keeping the coefficient of the amplitude.
