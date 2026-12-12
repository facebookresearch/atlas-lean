# Rhines–Young potential vorticity homogenization theorem

In a weakly dissipated, unforced subsurface layer of a steady quasi-geostrophic gyre, potential vorticity is uniform throughout any region filled with closed streamlines.

## Statement

Let $\psi_\varepsilon$ and $q_\varepsilon$ be the stream function and quasi-geostrophic potential vorticity of one layer of a steady flow on a planar domain, satisfying

$$
J(\psi_\varepsilon,q_\varepsilon)=\varepsilon\left[\nabla\cdot(\kappa\nabla q_\varepsilon)+F\right],\qquad J(A,B)=\partial_xA\,\partial_yB-\partial_yA\,\partial_xB,
$$

where $\kappa(x,y)>0$ is a smooth eddy diffusivity, $F$ is a smooth forcing and $\varepsilon>0$ is small. Assume smooth expansions $\psi_\varepsilon=\psi_0+\varepsilon\psi_1+O(\varepsilon^2)$, $q_\varepsilon=q_0+\varepsilon q_1+O(\varepsilon^2)$ uniformly with derivatives. Let $R$ be an open region on which $\nabla\psi_0\neq 0$ and every level set of $\psi_0$ is a single closed curve, the curves being nested. Then:

(i) $q_0=Q(\psi_0)$ on $R$ for a $C^1$ function $Q$;

(ii) for every closed streamline $C\subset R$ enclosing the region $A(C)$, with outward normal $\mathbf n$,

$$
Q'(\psi_0)\oint_C\kappa\,\nabla\psi_0\cdot\mathbf n\,ds=-\iint_{A(C)}F\,dA ;
$$

(iii) in particular, if $F=0$ on the union of the regions enclosed by streamlines in $R$ (the layer is not directly forced there), then $q_0$ is constant on $R$: potential vorticity is homogenized within the closed geostrophic contours.

## Depends on

- [Quasi-geostrophic potential vorticity equation](../potential-vorticity-and-baroclinic-instability/quasi-geostrophic-potential-vorticity-equation.md)
- [Sverdrup transport](../sverdrup-balance/sverdrup-transport.md)

## Proof depends on

- [Quasi-geostrophic potential vorticity equation](../potential-vorticity-and-baroclinic-instability/quasi-geostrophic-potential-vorticity-equation.md)

## Sources

- P. B. Rhines and W. R. Young, Homogenization of potential vorticity in planetary gyres, Journal of Fluid Mechanics 122 (1982).
- P. B. Rhines and W. R. Young, A theory of the wind-driven circulation. I. Mid-ocean gyres, Journal of Marine Research 40 (1982).
- G. K. Batchelor, On steady laminar flow with closed streamlines at large Reynolds number, Journal of Fluid Mechanics 1 (1956).
- J. Pedlosky, Ocean Circulation Theory, Springer, 1996.
