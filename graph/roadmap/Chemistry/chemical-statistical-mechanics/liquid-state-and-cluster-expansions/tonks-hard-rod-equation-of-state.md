# Tonks Exact Equation of State of Hard Rods

For $N$ hard rods of length $a$ confined to a segment of length $L\ge Na$, the configurational partition function is exactly $(L-Na)^N/N!$, so the pressure is $\beta p=\rho/(1-\rho a)$, analytic for $0<\rho<1/a$, with no phase transition.

Let $a>0$, $N\ge1$, $L\ge Na$ and $\beta>0$. A configuration is a point $(x_1,\dots,x_N)\in[0,L-a]^N$ of left endpoints, so that each rod $[x_i,x_i+a]$ lies in $[0,L]$, and rods may not overlap: $|x_i-x_j|\ge a$ for $i\ne j$. The configurational partition function is

$$
Z_N(L)=\frac{1}{N!}\int_{[0,L-a]^N}\prod_{1\le i<j\le N}\mathbf 1\{|x_i-x_j|\ge a\}\,dx_1\cdots dx_N .
$$

**Theorem.** (i) For every $N\ge1$ and $L\ge Na$, $Z_N(L)=(L-Na)^N/N!$; hence for $L>Na$ the finite-system pressure is $\beta p_N=\partial_L\ln Z_N(L)=N/(L-Na)$.

(ii) If $N\to\infty$ and $L\to\infty$ with $N/L\to\rho\in(0,1/a)$, then

$$
\frac1L\ln Z_N(L)\to\rho\Bigl(1+\ln\frac{1-\rho a}{\rho}\Bigr),\qquad \beta p_N\to\frac{\rho}{1-\rho a}.
$$

(iii) The limiting pressure $\beta p(\rho)=\rho/(1-\rho a)$ is real-analytic and strictly increasing on $(0,1/a)$, so the hard-rod fluid has no phase transition at any density.

## Context

This is the prototype exactly solvable interacting fluid and the reference model for one-dimensional liquid-state theory, density functionals and excluded-volume equations of state. It illustrates van Hove's theorem that short-range one-dimensional fluids have no phase transitions.

## Depends on

None.

## Proof depends on

None.

## Expansion

By symmetry the integral equals $N!$ times the integral over ordered configurations $x_1<\dots<x_N$, which are constrained by $x_{i+1}-x_i\ge a$ and $x_N\le L-a$. The shear $y_i=x_i-(i-1)a$ maps this region bijectively and measure-preservingly onto the simplex $0\le y_1\le\dots\le y_N\le L-Na$ of volume $(L-Na)^N/N!$. The thermodynamic limit then follows from Stirling's formula, and analyticity and monotonicity of $\rho/(1-\rho a)$ are elementary. Prerequisites include the volume of the ordered simplex, the change of variables for the shear, and Stirling asymptotics for $\ln N!$.

## Sources

- [L. Tonks, The complete equation of state of one, two and three-dimensional gases of hard elastic spheres, Phys. Rev. 50 (1936) 955-963](https://doi.org/10.1103/PhysRev.50.955)
