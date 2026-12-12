# Demkov-Kunike Two-State Model Exact Solution

For a two-state system with hyperbolic-secant coupling and hyperbolic-tangent detuning, the Schroedinger equation reduces to the Gauss hypergeometric equation and the transition probability has a closed form in hyperbolic cosines and a cosine.

Let $\hbar>0$, $T>0$, $\Omega_0\ge0$ and $\Delta_0,\Delta_1\in\mathbb{R}$, and set

$$
\Omega(t)=\Omega_0\,\mathrm{sech}(t/T),\qquad \Delta(t)=\Delta_0+\Delta_1\tanh(t/T),\qquad H(t)=\frac{\hbar}{2}\begin{pmatrix}-\Delta(t) & \Omega(t)\\ \Omega(t) & \Delta(t)\end{pmatrix}.
$$

Let $c(t)=(c_1(t),c_2(t))^{T}$ solve $i\hbar\,\dot c=H(t)c$ with $\lim_{t\to-\infty}|c_1(t)|=1$. Then the substitution $z=(1+\tanh(t/T))/2$, which maps $\mathbb{R}$ onto $(0,1)$, transforms the equation for the interaction-picture amplitudes into the Gauss hypergeometric equation, $\lim_{t\to+\infty}|c_2(t)|$ exists, and

$$
P:=\lim_{t\to+\infty}|c_2(t)|^2=\frac{\cosh(\pi T\Delta_1)-\cos\!\left(\pi T\sqrt{\Omega_0^2-\Delta_1^2}\right)}{\cosh(\pi T\Delta_0)+\cosh(\pi T\Delta_1)},
$$

where for $\Omega_0<|\Delta_1|$ the cosine is read as $\cosh\!\left(\pi T\sqrt{\Delta_1^2-\Omega_0^2}\right)$. Special cases: for $\Delta_1=0$ this is the Rosen-Zener formula $P=\sin^2(\pi\Omega_0T/2)\,\mathrm{sech}^2(\pi\Delta_0T/2)$; for $\Omega_0=0$ it gives $P=0$; and for fixed $\Omega_0>0$, $\Delta_0$ and $\Delta_1$ with $T\to\infty$ one has $P\to1$ if $|\Delta_1|>|\Delta_0|$ (the diabatic energies cross, giving adiabatic passage) and $P\to0$ if $|\Delta_1|<|\Delta_0|$ (no crossing).

## Context

The Demkov-Kunike model is an exactly solvable finite-duration curve-crossing model that interpolates between the non-crossing Rosen-Zener case and Landau-Zener-type crossing behavior, and it is a standard benchmark for population transfer by chirped pulses and in slow collisions.

## Depends on

- [Rosen-Zener Two-State Transition Formula](rosen-zener-transition-formula.md)

## Proof depends on

- [Rosen-Zener Two-State Transition Formula](rosen-zener-transition-formula.md)

## Expansion

In the variable $z$, both $dz/dt=2z(1-z)/T$ and $\Omega(t)=2\Omega_0\sqrt{z(1-z)}$ are algebraic in $z$, and the phase $\int\Delta\,dt$ produces factors $z^{\kappa_0}(1-z)^{\kappa_1}$ whose removal leaves a Gauss hypergeometric equation with parameters depending on $T\Delta_0$, $T\Delta_1$ and $T\sqrt{\Omega_0^2-\Delta_1^2}$. The initial condition at $z=0$ selects one Frobenius solution, and its behavior at $z=1$ is given by Gauss's connection formula as a ratio of Gamma functions. The reflection formula and modulus identities for $\Gamma(x+iy)$ convert the modulus squared into the stated hyperbolic expression; the Rosen-Zener case follows by setting $\Delta_1=0$ and using $1-\cos x=2\sin^2(x/2)$ and $1+\cosh y=2\cosh^2(y/2)$. Prerequisites include hypergeometric connection formulas, Gamma-function identities, and analytic continuation of the square root through $\Omega_0=|\Delta_1|$.

## Sources

- [K.-A. Suominen, B. M. Garraway, Population transfer in a level-crossing model with two time scales, Phys. Rev. A 45, 374-386 (1992)](https://doi.org/10.1103/PhysRevA.45.374)
- [E. E. Nikitin, S. Ya. Umanskii, Theory of Slow Atomic Collisions, Springer (1984), Ch. 7](https://doi.org/10.1007/978-3-642-82045-8)
