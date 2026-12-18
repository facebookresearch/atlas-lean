# Eckart Barrier Exact Transmission Coefficient

For the asymmetric Eckart barrier the stationary Schrödinger equation reduces to the hypergeometric equation, and the transmission probability has the closed form $T(E)=1-[\cosh 2\pi(\alpha-\beta)+\cosh 2\pi\delta]/[\cosh 2\pi(\alpha+\beta)+\cosh 2\pi\delta]$.

Let $m>0$ be the particle mass, $a>0$ a length, and $A,B\in\mathbb{R}$ with $B>|A|$. The Eckart potential on $\mathbb{R}$ is

$$
V(x)=\frac{A\,e^{x/a}}{1+e^{x/a}}+\frac{B\,e^{x/a}}{(1+e^{x/a})^2},
$$

so that $V(x)\to 0$ as $x\to-\infty$, $V(x)\to A$ as $x\to+\infty$, and $V$ has a single maximum $V_{\max}=(A+B)^2/(4B)$. Put $C=\hbar^2/(8ma^2)$ and, for energies $E>\max(0,A)$,

$$
\alpha=\frac12\sqrt{\frac{E}{C}},\qquad \beta=\frac12\sqrt{\frac{E-A}{C}},\qquad \delta=\frac12\sqrt{\frac{B-C}{C}},
$$

where, if $B<C$, $\delta$ is purely imaginary and $\cosh 2\pi\delta$ means $\cos\big(\pi\sqrt{1-B/C}\big)$.

**Statement.** For every $E>\max(0,A)$, the equation $-\frac{\hbar^2}{2m}\psi''+V\psi=E\psi$ has a unique solution that behaves as a transmitted plane wave $e^{ik_+x}$ as $x\to+\infty$ (with $k_+=\sqrt{2m(E-A)}/\hbar$), and the ratio of transmitted to incident probability current is

$$
T(E)=1-\frac{\cosh 2\pi(\alpha-\beta)+\cosh 2\pi\delta}{\cosh 2\pi(\alpha+\beta)+\cosh 2\pi\delta}.
$$

Moreover $T(E)=2\sinh(2\pi\alpha)\sinh(2\pi\beta)/[\cosh 2\pi(\alpha+\beta)+\cosh 2\pi\delta]$, $0<T(E)<1$, $T(E)\to 1$ as $E\to\infty$, and in the symmetric case $A=0$ the formula reduces to $T(E)=(\cosh 4\pi\alpha-1)/(\cosh 4\pi\alpha+\cosh 2\pi\delta)$, the exact transmission of the barrier $(B/4)\,\mathrm{sech}^2(x/(2a))$.

## Context

The Eckart barrier is the standard exactly solvable asymmetric one-dimensional tunneling model, widely used to compute transmission and tunneling corrections to reaction rate constants from a barrier height, a reaction energy and an imaginary frequency.

## Depends on

None.

## Proof depends on

None.

## Expansion

With $\xi=-e^{x/a}$ and the ansatz $\psi=(-\xi)^{i\alpha'}(1-\xi)^{\nu}f(\xi)$, the Schrödinger equation becomes Gauss's hypergeometric equation for $f$; the solution regular at $x=+\infty$ is a hypergeometric function, and its connection formula to $x=-\infty$ via Gamma functions yields the incident and reflected amplitudes. Simplifying the moduli of Gamma-function products with $|\Gamma(iy)|^2=\pi/(y\sinh\pi y)$ and $|\Gamma(\tfrac12+iy)|^2=\pi/\cosh\pi y$ gives the cosh formula, and current conservation $R+T=1$ gives the stated form. The bounds follow from $\cosh 2\pi(\alpha-\beta)\ge 1>-\cosh 2\pi\delta$ and positivity of the sinh form, and the limit from $\alpha-\beta\to 0$ and $\alpha+\beta\to\infty$ as $E\to\infty$. Prerequisites include the hypergeometric connection formulas, Gamma-function modulus identities, and the definition of transmission via asymptotic currents for potentials with exponential tails.

## Sources

- [C. Eckart, The penetration of a potential barrier by electrons, Phys. Rev. 35 (1930) 1303–1309](https://doi.org/10.1103/physrev.35.1303)
