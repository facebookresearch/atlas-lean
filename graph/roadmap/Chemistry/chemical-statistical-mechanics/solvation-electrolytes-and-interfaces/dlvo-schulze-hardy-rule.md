# DLVO Critical Coagulation and the Schulze-Hardy Rule

In DLVO theory for two planar double layers in a symmetric $z{:}z$ electrolyte, the repulsive energy barrier disappears exactly at a critical concentration proportional to $\gamma^4\varepsilon^3(kT)^5/(A^2z^6)$, which gives the Schulze-Hardy $z^{-6}$ law at high surface potential.

Work in SI units. Let $T>0$, let the solvent have permittivity $\varepsilon=\varepsilon_r\varepsilon_0>0$, let the electrolyte have number concentration $n>0$ of each of the two ion species with charges $\pm ze$, $z\geq 1$, and let $\kappa=\sqrt{2nz^2e^2/(\varepsilon kT)}$ be the inverse Debye length. Let $\psi_0$ be the surface potential and $\gamma=\tanh(ze\psi_0/(4kT))$, with $\gamma\neq 0$. Let $A>0$ be the Hamaker constant. The weak-overlap DLVO energy per unit area at plate separation $h>0$ is

$$
V(h)=\frac{64nkT\gamma^2}{\kappa}e^{-\kappa h}-\frac{A}{12\pi h^2}.
$$

Then $V(h)\to-\infty$ as $h\to 0^+$, $V(h)<0$ for all sufficiently large $h$, and $\sup_{h>0}V(h)>0$ if and only if $n<n_{c}$, where

$$
n_{c}=\frac{1179648\,\pi^2\exp(-4)\,\gamma^4\,\varepsilon^3(kT)^5}{A^2z^6e^6}.
$$

At $n=n_c$ the maximum of $V$ is exactly $0$, attained only at $h=2/\kappa$, where $V=V'=0$. As $\lvert\psi_0\rvert\to\infty$, $\gamma^4\to 1$ and $n_c\propto\varepsilon^3(kT)^5A^{-2}z^{-6}$.

## Context

The Schulze-Hardy rule, that the coagulating power of counterions rises steeply with valence, was the first quantitative triumph of DLVO theory of colloid stability and remains a standard design rule for flocculation and colloidal processing.

## Depends on

None.

## Proof depends on

None.

## Expansion

Write $V(h)=Be^{-\kappa h}-A/(12\pi h^2)$ with $B=64nkT\gamma^2/\kappa>0$. Then $\sup V>0$ iff $B>\inf_{h>0}Ae^{\kappa h}/(12\pi h^2)$, and the function $e^{\kappa h}/h^2$ has its unique minimum $\mathrm{e}^2\kappa^2/4$ at $h=2/\kappa$, so the criterion is $B>A\kappa^2\exp(2)/(48\pi)$. Since $B\propto n^{1/2}$ and $\kappa^2\propto n$, the criterion is equivalent to $n<n_c$, and solving the equality case gives the closed form, using $(3072\pi)^2/8=1179648\pi^2$. The physical inputs, namely the weak-overlap superposition form $64nkT\gamma^2e^{-\kappa h}/\kappa$ of the double-layer repulsion derived from the planar Poisson-Boltzmann equation and the nonretarded Hamaker attraction, are the modeling prerequisites; the remaining argument is single-variable calculus.

## Sources

- B. Derjaguin and L. Landau, Theory of the stability of strongly charged lyophobic sols and of the adhesion of strongly charged particles in solutions of electrolytes, Prog. Surf. Sci. 43 (1993) 30-59 (reprint of Acta Physicochim. URSS 14 (1941) 633). [doi:10.1016/0079-6816(93)90013-L](https://doi.org/10.1016/0079-6816%2893%2990013-L)
- E. J. W. Verwey and J. Th. G. Overbeek, Theory of the Stability of Lyophobic Colloids, Elsevier (1948). [WorldCat record search](https://search.worldcat.org/search?q=Verwey+Overbeek+Theory+of+the+Stability+of+Lyophobic+Colloids)
