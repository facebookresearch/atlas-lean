# Fellner–Morgan–Tang global classical solutions for mass-controlled quadratic reaction–diffusion systems

Quasi-positive reaction–diffusion systems with mass control and at most quadratic nonlinearities have unique global classical solutions in every space dimension; for the reversible reaction $A_1+A_2\rightleftharpoons A_3+A_4$ the solutions are moreover bounded uniformly in time.

Let $d\ge1$, let $\Omega\subset\mathbb{R}^d$ be a bounded domain with smooth boundary and outer normal $\nu$, let $d_1,\dots,d_m>0$, and let $f:\mathbb{R}^m\to\mathbb{R}^m$ be locally Lipschitz with:

- (quasi-positivity) $f_i(u)\ge0$ whenever $u\in[0,\infty)^m$ and $u_i=0$;
- (mass control) there are $a_1,\dots,a_m>0$ and $K_0,K_1\ge0$ with $\sum_ia_if_i(u)\le K_0+K_1\sum_iu_i$ for all $u\in[0,\infty)^m$;
- (quadratic growth) $|f(u)|\le K(1+|u|^2)$ for all $u\in[0,\infty)^m$.

Consider

$$\partial_tu_i=d_i\Delta u_i+f_i(u)\ \text{ in }\Omega\times(0,\infty),\qquad\nu\cdot\nabla u_i=0\ \text{ on }\partial\Omega\times(0,\infty),\qquad u_i(\cdot,0)=u_{i,0}\ge0,$$

with $u_{i,0}\in L^\infty(\Omega)$.

*Theorem.* (1) The system has a unique global classical solution, nonnegative and bounded on $\Omega\times(0,T)$ for every $T<\infty$. (2) For the mass-action system of $A_1+A_2\rightleftharpoons A_3+A_4$ with rate constants $k_\pm>0$,

$$f(u)=(k_-u_3u_4-k_+u_1u_2)\,(1,1,-1,-1),$$

the global classical solution is bounded uniformly in time: $\sup_{t\ge0}\|u_i(t)\|_{L^\infty(\Omega)}<\infty$ for $i=1,\dots,4$. Along it the masses $\int_\Omega(u_i+u_j)\,dx$ for $(i,j)\in\{(1,3),(1,4),(2,3),(2,4)\}$ are conserved. If one of them is zero, two species vanish identically and the remaining two solve decoupled heat equations.

## Context

Research-level analysis of reaction–diffusion systems. Global existence for mass-controlled systems, and the duality methods behind it, are surveyed by Pierre; Fellner, Morgan and Tang prove classical solutions in arbitrary dimension for quadratic nonlinearities. Mass control alone, without a growth restriction, does not prevent finite-time blow-up of $L^\infty$ norms, as the examples of Pierre and Schmitt show. For the reversible four-species reaction with positive conserved masses there is a unique positive constant equilibrium with those masses, and the uniform-in-time bounds make the entropy method available for proving convergence to it.

## Depends on

- [Quasipositive reaction-diffusion systems preserve nonnegativity](quasipositive-reaction-diffusion-systems-preserve-nonnegativity.md)

## Proof depends on

- [Quasipositive reaction-diffusion systems preserve nonnegativity](quasipositive-reaction-diffusion-systems-preserve-nonnegativity.md)
- [Left-null weighted totals have zero derivative under the rate law](../../conservation-laws-of-reaction-networks/stoichiometric-left-null-conserved.md)

## Expansion

(1) Local classical existence and nonnegativity follow from quasi-positivity. Mass control gives an $L^1$ bound, and the duality method gives an $L^2(\Omega\times(0,T))$ bound; improved duality estimates for quadratic nonlinearities give $L^{p}$ bounds for some $p>d/2+1$, and then $L^\infty$ bounds and global continuation by parabolic regularity. (2) For the four-species system, $u_1+u_3$, $u_1+u_4$, $u_2+u_3$ and $u_2+u_4$ satisfy duality estimates on every time window $[\tau,\tau+1]$ with constants independent of $\tau$, thanks to the conservation laws, which yields $L^p$ and then $L^\infty$ bounds uniform in time. Missing prerequisites: duality estimates for parabolic equations with Neumann conditions, maximal regularity, and uniform-in-time versions of these estimates for conservative systems.

## Sources

- K. Fellner, J. Morgan and B. Q. Tang, *Global classical solutions to quadratic systems with mass control in arbitrary dimensions*, Annales de l'Institut Henri Poincaré C, Analyse non linéaire 37 (2020), no. 2, 281–307, doi:10.1016/j.anihpc.2019.09.003.
- M. Pierre, *Global existence in reaction-diffusion systems with control of mass: a survey*, Milan Journal of Mathematics 78 (2010), no. 2, 417–455, doi:10.1007/s00032-010-0133-4.
- M. Pierre and D. Schmitt, *Blowup in reaction-diffusion systems with dissipation of mass*, SIAM Review 42 (2000), 93–106, doi:10.1137/s0036144599359735.
