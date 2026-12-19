# Frank-Kamenetskii Critical Parameter for Thermal Explosion

The steady thermal-explosion problem with exponential heat release has solutions exactly up to a critical Frank-Kamenetskii parameter, equal to about 0.878 for a slab, exactly 2 for a cylinder and about 3.32 for a sphere.

Let $\Omega \subset \mathbb{R}^n$ be the unit ball $B_1$ (for $n=1$ the slab $(-1,1)$ of half-width $1$; for $n=2$ the cross-section of an infinite cylinder of radius $1$). For $\delta>0$ consider the Gelfand–Bratu problem

$$
\Delta\theta + \delta\, e^{\theta} = 0 \ \text{in}\ \Omega, \qquad \theta = 0 \ \text{on}\ \partial\Omega,
$$

for classical solutions $\theta \in C^2(\Omega)\cap C(\overline{\Omega})$. Every such solution is positive in $\Omega$ and radially symmetric and decreasing.

(i) Critical values. For $n \in \{1,2,3\}$ there is $\delta_c(n)>0$ such that a classical solution exists if and only if $0<\delta \le \delta_c(n)$. Here

$$
\delta_c(1) = \max_{b>0} \frac{2b^2}{\cosh^2 b} \approx 0.8785, \qquad \delta_c(2) = 2, \qquad \delta_c(3) \approx 3.322,
$$

where the maximum for $n=1$ is attained at the root of $b\tanh b = 1$. For $n=1$ the solutions are $\theta = \ln\!\left(\cosh^2 b / \cosh^2(bx)\right)$ with $\delta = 2b^2/\cosh^2 b$; for $n=2$ they are $\theta = \ln\!\left( (1+B)^2/(1+Br^2)^2 \right)$ with $\delta = 8B/(1+B)^2$, $B>0$. For $n=1,2$ there are exactly two solutions when $0<\delta<\delta_c$ and exactly one when $\delta=\delta_c$.

(ii) Oscillation for $3 \le n \le 9$. The function $\theta^*(x) = -2\ln|x|$ is a singular solution with $\delta = 2(n-2)$. For $3 \le n \le 9$ the solution branch, parametrized by $\|\theta\|_\infty \in (0,\infty)$, has $\delta$ oscillating about $2(n-2)$ infinitely many times with amplitude tending to zero; hence the problem has infinitely many solutions at $\delta = 2(n-2)$, and for $\delta \ne 2(n-2)$ sufficiently close to $2(n-2)$ the number of solutions is finite but arbitrarily large.

(iii) Monotone branch for $n \ge 10$. For $n \ge 10$, $\delta$ is strictly increasing along the branch and tends to $2(n-2)$; there is exactly one classical solution for $0<\delta<2(n-2)$ and none for $\delta \ge 2(n-2)$.

## Context

In Frank-Kamenetskii's theory of thermal explosion, $\delta$ measures heat generation against conductive loss, and the loss of steady states at $\delta_c$ is the ignition criterion for a self-heating reactive solid or gas. The dimension-dependent multiplicity reveals that the bifurcation structure of this simple chemical model is remarkably delicate.

## Depends on

None.

## Proof depends on

None.

## Expansion

Positivity follows from the maximum principle and radial symmetry from the Gidas–Ni–Nirenberg moving-plane theorem, which reduces the problem to the ODE $\theta'' + \frac{n-1}{r}\theta' + \delta e^\theta = 0$, $\theta'(0)=0$, $\theta(1)=0$. The Emden scaling $\theta(r) = y(\sqrt{\lambda}\,r) - y(\sqrt{\lambda})$, with $y$ the solution of $y'' + \frac{n-1}{s}y' + e^{y}=0$, $y(0)=0$, shows that the solution set is the curve $\delta(s) = s^2 e^{y(s)}$, $s>0$. For $n=1,2$ explicit integration gives the formulas above; for $n \ge 3$ the Emden–Fowler change of variables $t=\ln s$, $z = y + 2t$ turns the ODE into an autonomous damped oscillator whose rest point is the singular solution, and its linearization has complex eigenvalues exactly when $(n-2)^2 < 8(n-2)$, i.e. $n<10$, which yields the oscillation, while for $n \ge 10$ monotonicity follows from a comparison with the singular solution. Prerequisites are the moving-plane symmetry theorem, existence and smooth dependence for the singular Emden ODE at $s=0$, and phase-plane analysis of the autonomous system.

## Sources

- [D. D. Joseph and T. S. Lundgren, Quasilinear Dirichlet problems driven by positive sources, Arch. Rational Mech. Anal. 49 (1973) 241–269](https://doi.org/10.1007/bf00250508)
