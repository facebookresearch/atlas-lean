# Shuttleworth Equation for Surface Stress

The surface stress of a solid, the work per unit area of elastically straining its surface, equals the surface free energy plus its strain derivative: $f_{ij}=\gamma\delta_{ij}+\partial\gamma/\partial\varepsilon_{ij}$. For liquids the derivative vanishes and $f=\gamma$, but for solids the two differ.

Let a solid surface have reference area $A_0>0$ and let $\varepsilon=(\varepsilon_{ij})_{i,j=1,2}$ be a symmetric in-plane strain tensor, the surface being deformed by $I+\varepsilon$, so that its area is $A(\varepsilon)=A_0\det(I+\varepsilon)$. Let $\gamma(\varepsilon)$, the surface free energy per unit (current) area at fixed temperature and composition, be $C^1$ near $\varepsilon=0$, and let $\Gamma(\varepsilon)=A(\varepsilon)\gamma(\varepsilon)$ be the total surface free energy. For a symmetric index pair let $\partial/\partial\varepsilon_{ij}$ denote the derivative along $E^{(ij)}=\tfrac12(e_i\otimes e_j+e_j\otimes e_i)$. Define the surface stress at the reference state by

$$
f_{ij}=\frac{1}{A_0}\,\frac{\partial\Gamma}{\partial\varepsilon_{ij}}\Big|_{\varepsilon=0},
$$

so that the reversible work of an infinitesimal elastic deformation is $d\Gamma=A_0\sum_{i,j}f_{ij}\,d\varepsilon_{ij}$. Then

$$
f_{ij}=\gamma(0)\,\delta_{ij}+\frac{\partial\gamma}{\partial\varepsilon_{ij}}(0).
$$

**Consequences.** (a) If $\gamma$ does not depend on strain (a liquid), then $f_{ij}=\gamma\delta_{ij}$. (b) If $\gamma$ depends on strain only through the area, $\gamma(\varepsilon)=g(A(\varepsilon)/A_0)$ with $g\in C^1$, then $f_{ij}=f\delta_{ij}$ with $f=\gamma+A\,d\gamma/dA$ at $A=A_0$. (c) In general $f\neq\gamma$ for a solid: the work of creating new surface at fixed structure is $\gamma\,dA$, while the work of stretching existing surface is governed by $f$.

## Context

The distinction between surface energy and surface stress is fundamental in solid-surface thermodynamics: surface stress drives surface reconstructions, adsorbate-induced bending of thin plates, and lattice contraction of nanoparticles. Herring developed the companion thermodynamics of anisotropic and curved crystal surfaces.

## Depends on

None.

## Proof depends on

None.

## Expansion

By the product rule, $\partial\Gamma/\partial\varepsilon_{ij}=\gamma\,\partial A/\partial\varepsilon_{ij}+A\,\partial\gamma/\partial\varepsilon_{ij}$. Jacobi's formula gives the directional derivative of $\det(I+\varepsilon)$ along $E^{(ij)}$ as $\det(I+\varepsilon)\,\mathrm{tr}\big((I+\varepsilon)^{-1}E^{(ij)}\big)$, which equals $\delta_{ij}$ at $\varepsilon=0$; dividing by $A_0$ gives the formula. Consequence (b) follows from the chain rule since $\partial(A/A_0)/\partial\varepsilon_{ij}=\delta_{ij}$ at the reference state. The prerequisites are Jacobi's formula for derivatives of determinants, calculus on the space of symmetric tensors, and the thermodynamic identification of $\Gamma$ as the reversible work at fixed temperature and composition.

## Sources

- [R. Shuttleworth, The surface tension of solids, Proc. Phys. Soc. A 63 (1950) 444–457](https://doi.org/10.1088/0370-1298/63/5/302)
- [C. Herring, Some theorems on the free energies of crystal surfaces, Phys. Rev. 82 (1951) 87–93](https://doi.org/10.1103/PhysRev.82.87)
