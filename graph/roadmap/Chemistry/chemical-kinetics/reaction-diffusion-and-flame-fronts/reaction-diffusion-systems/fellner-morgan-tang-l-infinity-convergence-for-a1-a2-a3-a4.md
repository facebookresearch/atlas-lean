# Fellner–Morgan–Tang exponential $L^\infty$ convergence for the reversible reaction $A_1+A_2\rightleftharpoons A_3+A_4$

For the reaction–diffusion system of the reversible reaction $A_1+A_2\rightleftharpoons A_3+A_4$ with homogeneous Neumann conditions, every nonnegative bounded initial datum with positive conserved masses gives a unique global classical solution, which converges exponentially in $L^\infty$ to the nonnegative constant equilibrium with the same masses, which is positive unless $u_{1,0}=u_{4,0}=0$; in particular it is bounded uniformly in time.

Let $n\ge1$, let $\Omega\subset\mathbb{R}^n$ be a bounded domain with smooth boundary and outer normal $\nu$, and let $d_1,\dots,d_4>0$. With the forward and backward rate constants normalized to $1$, as in the source, the mass-action system is

$$\partial_tu_i-d_i\Delta u_i=f_i(u),\qquad f_1=f_2=-u_1u_2+u_3u_4,\qquad f_3=f_4=u_1u_2-u_3u_4,$$

in $\Omega\times(0,\infty)$, with $\nabla u_i\cdot\nu=0$ on $\partial\Omega\times(0,\infty)$ and $u_i(\cdot,0)=u_{i,0}$, where $u_{i,0}\in L^\infty(\Omega)$ and $u_{i,0}\ge0$. The masses $M_{13}=\int_\Omega(u_{1,0}+u_{3,0})\,dx$, $M_{23}=\int_\Omega(u_{2,0}+u_{3,0})\,dx$ and $M_{24}=\int_\Omega(u_{2,0}+u_{4,0})\,dx$ form the initial mass vector $M=(M_{13},M_{23},M_{24})$. Nonnegativity of the data gives $D:=M_{13}+M_{24}-M_{23}=\int_\Omega(u_{1,0}+u_{4,0})\,dx\ge0$. For every such $M\in(0,\infty)^3$ there is a unique nonnegative constant equilibrium $u_\infty=(u_{1\infty},u_{2\infty},u_{3\infty},u_{4\infty})$ with

$$u_{1\infty}u_{2\infty}=u_{3\infty}u_{4\infty},\qquad|\Omega|(u_{1\infty}+u_{3\infty})=M_{13},\qquad|\Omega|(u_{2\infty}+u_{3\infty})=M_{23},\qquad|\Omega|(u_{2\infty}+u_{4\infty})=M_{24},$$

namely

$$u_\infty=\frac{1}{|\Omega|(M_{13}+M_{24})}\bigl(M_{13}D,\ M_{23}M_{24},\ M_{13}M_{23},\ M_{24}D\bigr).$$

It is positive exactly when $D>0$, that is, when $M_{13}+M_{24}>M_{23}$, or equivalently $\int_\Omega(u_{1,0}+u_{4,0})\,dx>0$. When $D=0$, that is, when $u_{1,0}=u_{4,0}=0$ almost everywhere, it is the boundary equilibrium $u_\infty=|\Omega|^{-1}(0,M_{24},M_{13},0)$.

*Theorem.* Fix $M\in(0,\infty)^3$, as in the source. For every nonnegative initial datum $u_0\in L^\infty(\Omega)^4$ with initial mass vector $M$ there is a unique global nonnegative classical solution $u$, and there are $C_0>0$ and $\lambda_0>0$ with

$$\sum_{i=1}^4\|u_i(t)-u_{i\infty}\|_{L^\infty(\Omega)}\le C_0e^{-\lambda_0t}\qquad\text{for all }t\ge0 ,$$

where $u_\infty$ is the equilibrium above: positive if $D>0$, and the boundary equilibrium if $D=0$. In particular $\sup_{t\ge0}\|u_i(t)\|_{L^\infty(\Omega)}<\infty$ for $i=1,\dots,4$.

## Context

Research-level analysis of reaction–diffusion systems. In every space dimension $n$, global classical solutions of this system were obtained earlier by Kanel' for $\Omega=\mathbb{R}^n$ and later by Caputo, Goudon and Vasseur and by Souplet, whose arguments use the entropy inequality $\sum_if_i(u)\log u_i\le0$; as the source remarks, those results give no a priori bounds in time, so $L^\infty$ convergence does not follow from them directly. Exponential convergence in $L^1$ to the positive equilibrium was known for renormalized, weak and strong solutions; the polynomial-in-time $L^\infty$ bounds of the general theorem, combined with that $L^1$ convergence, upgrade it to $L^\infty$ convergence.

## Depends on

- [Fellner–Morgan–Tang global classical solutions for mass-controlled quadratic reaction–diffusion systems](fellner-morgan-tang-quadratic-mass-control-global-solutions.md)

## Proof depends on

- [Fellner–Morgan–Tang global classical solutions for mass-controlled quadratic reaction–diffusion systems](fellner-morgan-tang-quadratic-mass-control-global-solutions.md)
- [Left-null weighted totals have zero derivative under the rate law](../../conservation-laws-of-reaction-networks/stoichiometric-left-null-conserved.md)

## Expansion

Existence and uniqueness come from the general theorem, since $\sum_if_i=0$, the nonlinearities are quasi-positive and quadratic. The equilibrium formula follows by eliminating $u_{1\infty},u_{2\infty},u_{4\infty}$ through the mass relations, which turns $u_{1\infty}u_{2\infty}=u_{3\infty}u_{4\infty}$ into a linear equation for $u_{3\infty}$. If $D=0$, uniqueness forces $u_1=u_4\equiv0$, so $u_2$ and $u_3$ solve Neumann heat equations and converge exponentially in $L^\infty$ to their means $M_{24}/|\Omega|$ and $M_{13}/|\Omega|$. If $D>0$, the $L^1$ exponential convergence to $u_\infty$, the polynomial growth bound on $\|u_i(t)\|_{L^\infty}$ and the heat-semigroup smoothing estimate on unit time windows give a uniform-in-time $L^\infty$ bound and then, by interpolation, exponential convergence in $L^\infty$. A good expansion adds planned pages for the conservation of the three masses, the existence and uniqueness of $u_\infty$, the exponential $L^1$ convergence to it, and the Neumann heat-semigroup $L^p$–$L^\infty$ estimate.

## Sources

- K. Fellner, J. Morgan and B. Q. Tang, *Global classical solutions to quadratic systems with mass control in arbitrary dimensions*, Annales de l'Institut Henri Poincaré C, Analyse non linéaire 37 (2020), no. 2, 281–307, doi:10.1016/j.anihpc.2019.09.003; arXiv:1808.01315, Section 5.1, Theorem 5.1 and the remark after it.
- Ya. I. Kanel', *Solvability in the large of a system of reaction–diffusion equations with the balance condition*, Differentsial'nye Uravneniya 26 (1990), 448–458; English translation in Differential Equations 26 (1990), 331–339.
- M. C. Caputo, T. Goudon and A. F. Vasseur, *Solutions of the 4-species quadratic reaction-diffusion system are bounded and $C^\infty$-smooth, in any space dimension*, Analysis & PDE 12 (2019), no. 7, 1773–1804, doi:10.2140/apde.2019.12.1773.
- P. Souplet, *Global existence for reaction–diffusion systems with dissipation of mass and quadratic growth*, Journal of Evolution Equations 18 (2018), no. 4, 1713–1720, doi:10.1007/s00028-018-0458-y.
