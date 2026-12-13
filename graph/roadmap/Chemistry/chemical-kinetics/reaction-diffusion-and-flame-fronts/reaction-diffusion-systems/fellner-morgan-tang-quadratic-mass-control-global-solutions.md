# Fellner–Morgan–Tang global classical solutions for mass-controlled quadratic reaction–diffusion systems

Quasi-positive reaction–diffusion systems with mass control and at most slightly super-quadratic nonlinearities have unique global classical solutions in every space dimension, with $L^\infty$ norms growing at most polynomially in time under mass conservation and decaying exponentially under strict mass dissipation.

Let $n\ge1$, let $\Omega\subset\mathbb{R}^n$ be a bounded domain with $C^\infty$ boundary and outer normal $\nu$, lying locally on one side of $\partial\Omega$, let $N\ge1$ and $d_1,\dots,d_N>0$, and let $f=(f_1,\dots,f_N):\mathbb{R}^N\to\mathbb{R}^N$ satisfy, with $\mathbb{R}^N_+=[0,\infty)^N$:

- (mass control) there are $K_0\ge0$ and $K_1\in\mathbb{R}$ with $\sum_{i=1}^Nf_i(u)\le K_0+K_1\sum_{i=1}^Nu_i$ for all $u\in\mathbb{R}^N_+$;
- (local Lipschitz continuity and quasi-positivity) each $f_i$ is locally Lipschitz, and $f_i(u)\ge0$ whenever $u\in\mathbb{R}^N_+$ and $u_i=0$;
- (slightly super-quadratic growth) there are $K>0$ and $\varepsilon>0$, sufficiently small as specified by the source, with $|f_i(u)|\le K(1+|u|^{2+\varepsilon})$ for all $u\in\mathbb{R}^N$ and all $i$.

Consider

$$\partial_tu_i-d_i\Delta u_i=f_i(u)\ \text{ in }\Omega\times(0,T),\qquad\nabla u_i\cdot\nu=0\ \text{ on }\partial\Omega\times(0,T),\qquad u_i(\cdot,0)=u_{i,0},$$

with $u_{i,0}\in L^\infty(\Omega)$ and $u_{i,0}\ge0$ almost everywhere. A *classical solution* on $(0,T)$ is a $u$ with $u_i\in C([0,T);L^p(\Omega))\cap C^\infty((0,T)\times\overline\Omega)$ for every $p>n$ that satisfies each equation pointwise.

*Theorem.* There is a unique global classical solution. Moreover:

1. if $K_1=0$, there are constants $L_0$, depending on $\Omega,n,N,d_i,K,K_0,\varepsilon$ and $\|u_{i,0}\|_{L^\infty(\Omega)}$, and $\xi>0$ with $\|u_i(t)\|_{L^\infty(\Omega)}\le L_0(1+t^\xi)$ for all $t\ge0$ and all $i$;
2. if $K_0=0$ and $K_1<0$, there are $L_1>0$ and $\mu>0$ with $\|u_i(t)\|_{L^\infty(\Omega)}\le L_1e^{-\mu t}$ for all $t\ge0$ and all $i$.

## Context

Research-level analysis of reaction–diffusion systems. Global existence for mass-controlled systems, and the duality methods behind it, are surveyed by Pierre; Fellner, Morgan and Tang prove classical solutions in arbitrary dimension for nonlinearities of at most slightly super-quadratic growth. Mass control alone, without a growth restriction, does not prevent finite-time blow-up of $L^\infty$ norms, as the examples of Pierre and Schmitt show. The source also treats the weighted mass control $\sum_i\alpha_if_i(u)\le K_0+K_1\sum_iu_i$ with $\alpha_i>0$ (its Remark 1.1). For the reversible reaction $A_1+A_2\rightleftharpoons A_3+A_4$ the theorem yields exponential convergence to equilibrium in $L^\infty$ ([Fellner–Morgan–Tang exponential $L^\infty$ convergence for the reversible reaction $A_1+A_2\rightleftharpoons A_3+A_4$](fellner-morgan-tang-l-infinity-convergence-for-a1-a2-a3-a4.md)).

## Depends on

- [Quasipositive reaction-diffusion systems preserve nonnegativity](quasipositive-reaction-diffusion-systems-preserve-nonnegativity.md)

## Proof depends on

- [Quasipositive reaction-diffusion systems preserve nonnegativity](quasipositive-reaction-diffusion-systems-preserve-nonnegativity.md)

## Expansion

Local classical existence and nonnegativity follow from quasi-positivity. Mass control gives an $L^1$ bound, and the duality method gives an $L^2(\Omega\times(0,T))$ bound; improved duality estimates and Hölder continuity estimates for the growth assumed give $L^\infty$ bounds and global continuation, first under the equality $\sum_if_i=0$ and then in general. A good expansion adds planned pages for duality estimates for parabolic equations with Neumann conditions, maximal regularity, and Hölder continuity of solutions of parabolic equations with bounded right-hand sides.

## Sources

- K. Fellner, J. Morgan and B. Q. Tang, *Global classical solutions to quadratic systems with mass control in arbitrary dimensions*, Annales de l'Institut Henri Poincaré C, Analyse non linéaire 37 (2020), no. 2, 281–307, doi:10.1016/j.anihpc.2019.09.003; arXiv:1808.01315, Theorem 1.1 and Definition 1.1.
- M. Pierre, *Global existence in reaction-diffusion systems with control of mass: a survey*, Milan Journal of Mathematics 78 (2010), no. 2, 417–455, doi:10.1007/s00032-010-0133-4.
- M. Pierre and D. Schmitt, *Blowup in reaction-diffusion systems with dissipation of mass*, SIAM Review 42 (2000), no. 1, 93–106, doi:10.1137/s0036144599359735.
