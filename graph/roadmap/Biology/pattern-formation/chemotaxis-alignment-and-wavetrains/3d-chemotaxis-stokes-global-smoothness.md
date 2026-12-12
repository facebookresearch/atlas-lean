# Global smoothness for the 3D chemotaxis-Stokes system with large data

For the three-dimensional chemotaxis–Stokes system modeling oxygen-consuming bacteria in a fluid, it is open whether every admissible initial datum, without smallness conditions, generates a global classical solution, or whether the cell density can blow up in $L^\infty$ in finite time.

**System.** Let $\Omega\subset\mathbb{R}^3$ be a bounded domain with smooth boundary and outer normal $\nu$, and let $\Phi\in W^{2,\infty}(\Omega)$ be a fixed gravitational potential. For a cell density $n\ge 0$, an oxygen concentration $c\ge 0$, a fluid velocity $u$ and a pressure $P$, consider the chemotaxis–Stokes system with the prototypical choices $\chi\equiv 1$ and $f(s)=s$:

$$n_t+u\cdot\nabla n=\Delta n-\nabla\cdot(n\nabla c),\qquad c_t+u\cdot\nabla c=\Delta c-nc,$$

$$u_t=\Delta u+\nabla P+n\nabla\Phi,\qquad \nabla\cdot u=0,$$

in $\Omega\times(0,\infty)$, with $\partial_\nu n=\partial_\nu c=0$ and $u=0$ on $\partial\Omega$. Initial data are $n_0\in C^0(\overline{\Omega})$ with $n_0\ge 0$ and $n_0\not\equiv 0$, $c_0\in W^{1,\infty}(\Omega)$ with $c_0\ge 0$, and $u_0\in D(A^\vartheta)$ for some $\vartheta\in(\tfrac34,1)$, where $A$ is the Stokes operator with Dirichlet boundary conditions. This is the system obtained from the chemotaxis–Navier–Stokes system by dropping the convective term $(u\cdot\nabla)u$.

**Question.** Does every such initial datum generate a global classical solution, or is there an initial datum whose classical solution satisfies $\limsup_{t\uparrow T}\|n(\cdot,t)\|_{L^\infty(\Omega)}=\infty$ for some $T<\infty$?

## What would settle it

A proof of global classical solvability for all admissible data, or an explicit admissible datum whose solution blows up in finite time.

## Status

Status (as of 2026-12-12): Open problem as posed by Winkler (2017, Section 1 of arXiv:1506.05592v1). This page records the cited open problem and asserts no theorem or independent status certification beyond the cited sources.

Winkler writes that for the chemotaxis–Stokes system in three dimensions "all these solutions constructed so far are merely weak solutions, with widely unknown boundedness and regularity properties which in fact might be poor so as to be consistent with several conceivable types of blow-up phenomena, for example of finite-time blow up of $n$ with respect to the norm in $L^\infty(\Omega)$". In the same paper he proves that, for the full three-dimensional chemotaxis–Navier–Stokes system, the constructed global weak solutions become smooth after some waiting time and approach the spatially homogeneous equilibrium; that result concerns eventual smoothness, not global smoothness from time zero. Earlier, Winkler (2012) proved global classical solvability for large data in two dimensions and global weak solvability for the three-dimensional chemotaxis–Stokes system, and Winkler (2016) constructed global weak solutions for the three-dimensional chemotaxis–Navier–Stokes system. The model is due to Tuval et al. The problem on this page is the initial-boundary value problem on a bounded domain, with Neumann conditions for $n$ and $c$ and the no-slip condition for $u$; it is distinct from the Cauchy problem in $\mathbb{R}^3$ addressed in the preprint under Remarks.

## Remarks

The source's claims beyond the statement above. Shi, Wang and Yang state in their abstract: "We prove the global existence and uniqueness of classical solutions to the Cauchy problem in $\mathbb R^3$ for smooth initial data with finite density mass and moment and finite signal Fisher information, without any smallness assumptions" (arXiv:2609.35204v2, Abstract). The source is an unrefereed preprint.

## Depends on

None.

## Proof depends on

None.

## Expansion

A formal statement defines the coupled system above with its boundary conditions, the Stokes operator domain $D(A^\vartheta)$, classical solutions on $\Omega\times(0,T)$ and the maximal existence time $T_{\max}$. The open problem is the proposition `∀ data admissible, Tmax data = ⊤` or its negation witnessed by a specific datum.

## Sources

- M. Winkler, *How far do chemotaxis-driven forces influence regularity in the Navier–Stokes system?*, Transactions of the American Mathematical Society 369 (2017), 3067–3125; Section 1 in arXiv:1506.05592v1. <https://doi.org/10.1090/tran/6733>
- M. Winkler, *Global large-data solutions in a chemotaxis-(Navier–)Stokes system modeling cellular swimming in fluid drops*, Communications in Partial Differential Equations 37 (2012), 319–351. <https://doi.org/10.1080/03605302.2011.591865>
- M. Winkler, *Global weak solutions in a three-dimensional chemotaxis–Navier–Stokes system*, Annales de l'Institut Henri Poincaré C, Analyse Non Linéaire 33 (2016), 1329–1352. <https://doi.org/10.1016/j.anihpc.2015.05.002>
- F. Shi, W. Wang and G. Yang, *Global regularity for the chemotaxis–Stokes system with signal consumption in $\mathbb{R}^3$*, preprint, arXiv:2609.35204v2 (2026), Abstract. <https://arxiv.org/abs/2609.35204v2>
- I. Tuval et al., *Bacterial swimming and oxygen transport near contact lines*, Proceedings of the National Academy of Sciences 102 (2005), 2277–2282. <https://doi.org/10.1073/pnas.0406724102>
