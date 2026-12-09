# Madelung hydrodynamic form of the Schrödinger equation

Where the wave function does not vanish, writing it as $\sqrt\rho\,e^{iS/\hbar}$ turns the Schrödinger equation of a charged particle into a continuity equation for the density $\rho$ and a Hamilton–Jacobi equation for the phase $S$ with the extra quantum term $-\frac{\hbar^2}{2m}\Delta\sqrt\rho/\sqrt\rho$.

**Theorem.** Let $U,I,m,\hbar,q,\varphi,A$ be as for the [probability current in an electromagnetic field](probability-current-in-an-electromagnetic-field.md). Let $R:I\times U\to(0,\infty)$ and $S:I\times U\to\mathbb R$ each have continuous partial derivatives of first order in $t$ and up to second order in the space variables, and let $\psi=R\,e^{iS/\hbar}$ and

$$
v=\frac1m\big(\nabla S-qA\big).
$$

Then $\psi$ solves the Schrödinger equation with potentials $(\varphi,A)$ on $I\times U$ if and only if

$$
\partial_t(R^2)+\nabla\cdot(R^2v)=0\qquad\text{and}\qquad\partial_tS+\frac m2|v|^2+q\varphi-\frac{\hbar^2}{2m}\,\frac{\Delta R}{R}=0
$$

on $I\times U$. In that case the probability current of $\psi$ is $J=R^2v$, so the first equation is the continuity equation for $\rho=R^2$.

Taking the gradient of the second equation, when $d=3$, $R$ is three times and $S$ twice continuously differentiable in all variables, and $\varphi$ and $A$ are continuously differentiable in all variables, gives the Euler-type equation $m(\partial_t+v\cdot\nabla)v=q(E+v\times B)+\nabla\big(\frac{\hbar^2}{2m}\Delta\sqrt\rho/\sqrt\rho\big)$ with $E=-\nabla\varphi-\partial_tA$ and $B=\nabla\times A$: a charged fluid under the Lorentz force and a force from the density alone. Feynman derives these equations for the macroscopic wave function of a superconductor, where the last term is negligible on large scales. The equivalence requires $\psi\ne0$ and a phase $S$ defined on all of $I\times U$; near a zero of $\psi$, or around a hole in $U$ where the phase winds, the decomposition fails, which is the situation of [fluxoid quantization](../superconducting-order-parameter/fluxoid-quantization-along-a-current-free-loop.md).

## Expansion

With $w=\nabla S-qA=mv$, the product rule gives $(-i\hbar\nabla-qA)\psi=e^{iS/\hbar}(-i\hbar\nabla R+Rw)$, and applying the operator once more,

$$
(-i\hbar\nabla-qA)\cdot(-i\hbar\nabla-qA)\psi=e^{iS/\hbar}\big(-\hbar^2\Delta R+R|w|^2-i\hbar(2\nabla R\cdot w+R\,\nabla\cdot w)\big),
$$

while $i\hbar\,\partial_t\psi=e^{iS/\hbar}(i\hbar\,\partial_tR-R\,\partial_tS)$. Dividing the Schrödinger equation by $e^{iS/\hbar}$ and separating real and imaginary parts, which is legitimate because $R$, $S$, $w$ and $\varphi$ are real, the real part divided by $-R$ is the second equation, and the imaginary part multiplied by $2R/\hbar$ is $\partial_t(R^2)=-\frac1m\nabla\cdot(R^2w)$. The formula $J=R^2v$ is the definition of the current evaluated on $\psi=Re^{iS/\hbar}$, where $\operatorname{Im}(\overline\psi\nabla\psi)=R^2\nabla S/\hbar$. For the gradient form use $\frac12\nabla|v|^2=(v\cdot\nabla)v+v\times(\nabla\times v)$ and $\nabla\times v=-\frac qmB$.

Statement prerequisites:

- [Probability current and continuity equation in an electromagnetic field](probability-current-in-an-electromagnetic-field.md)

Proof prerequisites:

- [Probability current and continuity equation in an electromagnetic field](probability-current-in-an-electromagnetic-field.md)

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. III, New Millennium Edition, online edition, California Institute of Technology, Section 21-8, with Sections 21-2 and 21-4 ([official online edition](https://www.feynmanlectures.caltech.edu/III_21.html#Ch21-S8)); the source writes the wave function through its density and phase and derives the hydrodynamic equations of motion with the quantum-mechanical term.
