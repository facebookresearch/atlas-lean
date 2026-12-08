# Equilibrium of non-conservative wave pinning

This page is about the non-conservative extension of the wave-pinning model. In this extension, active GTPase is degraded and inactive GTPase is synthesised, so the total amount is no longer conserved. The page asks which spatially homogeneous equilibria this extension has.

Let $\Omega\subset\mathbb R^d$ be a bounded domain with outward normal $n$, and let $\partial_n$ denote the derivative along $n$ on $\partial\Omega$. Let $u(x,t)\ge0$ and $v(x,t)\ge0$ be the active (membrane-bound) and inactive (cytosolic) forms of a GTPase, nondimensionalised so that $v$ has diffusion coefficient $1$ and $u$ has diffusion coefficient $0<\delta\ll1$. Let $A(u)=k+\gamma u^n/(1+u^n)$ be the activation rate, with basal activation $k>0$, Hill-type positive feedback of strength $\gamma>0$ and order $n\ge2$. Let $f(u,v)=A(u)v-\eta u$, with inactivation rate $\eta>0$. Let $\theta>0$ be the degradation rate of active GTPase and $\alpha>0$ the synthesis rate of inactive GTPase. A homogeneous equilibrium is a solution $(u,v)$ that is constant in both $x$ and $t$.

**Proposition.** The non-conservative extension adds degradation of active and synthesis of inactive GTPase, $\partial_tu=\delta\nabla^2u+f-\theta u$, $\partial_tv=\nabla^2v-f+\alpha$, with $\partial_n u=\partial_n v=0$ on $\partial\Omega$; it has the unique homogeneous equilibrium $u_*=\alpha/\theta$, $v_*=(\alpha+\eta u_*)/A(u_*)$ with $A(u)=k+\gamma u^n/(1+u^n)$.

## Expansion

In the non-conservative extension, local equilibria $u_L$ at the global $v_*$ satisfy $u_L/u_*=A(u_L)/A(u_*)$. This equation has no nontrivial solution for small $\gamma$.

## Sources

- Y. Liu, E. G. Rens, L. Edelstein-Keshet, "Spots, stripes, and spiral waves in models for static and motile cells: GTPase patterns in cells", J. Math. Biol. 82 (2021), article 28, Section 4.3 (Non-conservative (NC) model), equilibrium stated before Equation (4), <https://doi.org/10.1007/s00285-021-01550-0>, PMCID PMC7929972.
