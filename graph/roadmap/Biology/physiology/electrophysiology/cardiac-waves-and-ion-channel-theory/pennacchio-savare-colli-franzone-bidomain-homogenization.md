# Pennacchio-Savare-Colli Franzone homogenization derivation of the bidomain model

The macroscopic bidomain model is the homogenization limit of a microscopic model of cardiac cells: as the cell size tends to zero, membrane potentials two-scale converge on the oscillating membrane to the solution of the bidomain system with conductivities given by cell problems.

Let $\Omega\subset\mathbb{R}^3$ be bounded Lipschitz and $Y$ a periodic cell split into phases $Y_i,Y_e$ with Lipschitz interface $\Gamma_Y$, both periodic extensions connected. For $\varepsilon>0$ let $\Omega^i_\varepsilon,\Omega^e_\varepsilon$ be the $\varepsilon$-periodic domains with membrane $\Gamma_\varepsilon$ and $\mathbf n$ the unit normal on $\Gamma_\varepsilon$ pointing into $\Omega^i_\varepsilon$. Let $\operatorname{div}(M_i\nabla u_i)=0$, $\operatorname{div}(M_e\nabla u_e)=0$ with uniformly elliptic periodic conductivities, homogeneous Neumann conditions on $\partial\Omega$, and on $\Gamma_\varepsilon$

$$
M_i\nabla u_i\cdot\mathbf n=M_e\nabla u_e\cdot\mathbf n=\varepsilon\bigl(c_m\partial_tv+I_{\mathrm{ion}}(v,w)\bigr),\qquad \partial_tw=g(v,w),\qquad v=u_i-u_e ,
$$

with FitzHugh-Nagumo-type $I_{\mathrm{ion}},g$ and $v=v^0$, $w=w^0$ on $\Gamma_\varepsilon$ at $t=0$, $v^0\in C^1(\overline\Omega)$, $w^0\in C(\overline\Omega)$.

**Theorem (Pennacchio, Savare and Colli Franzone, 2005).** Under the hypotheses above the cell problems give positive definite $M_i^{\mathrm{hom}},M_e^{\mathrm{hom}}$, and as $\varepsilon\to0$, $(v_\varepsilon,w_\varepsilon)$ two-scale converge on $\Gamma_\varepsilon$ to $(v,w)$ independent of the fast variable, solving with $\chi=|\Gamma_Y|/|Y|$

$$
\chi\bigl(c_m\partial_tv+I_{\mathrm{ion}}(v,w)\bigr)=\operatorname{div}(M_i^{\mathrm{hom}}\nabla u_i)=-\operatorname{div}(M_e^{\mathrm{hom}}\nabla u_e),\quad \partial_tw=g(v,w),\quad M^{\mathrm{hom}}_{i,e}\nabla u_{i,e}\cdot\boldsymbol\nu=0\ \text{on }\partial\Omega ,
$$

with $v=u_i-u_e$, $v(0)=v^0$ and $w(0)=w^0$.

## Depends on

- [Bidomain model of cardiac tissue](../tissue-models/bidomain-model.md)

## Proof depends on

- [Bidomain model of cardiac tissue](../tissue-models/bidomain-model.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Microscopic model with intra- and extracellular domains, the membrane current law with the normal pointing into the intracellular phase and epsilon scaling, Neumann data and restricted initial data
2. Periodic cell problems on connected periodic phases and positive definiteness of the homogenized tensors
3. Two-scale convergence on the oscillating membrane for the transmembrane potential and gating variable, and identification of the full macroscopic bidomain system

## Sources

- [M. Pennacchio, G. Savare and P. Colli Franzone, *Multiscale modeling for the bioelectric activity of the heart*, SIAM J. Math. Anal. 37 (2005), 1333-1370](https://doi.org/10.1137/040615249)
