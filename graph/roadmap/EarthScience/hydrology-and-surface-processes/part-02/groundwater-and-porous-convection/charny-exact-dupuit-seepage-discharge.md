# Charny Exact Dupuit Seepage Discharge

Charny (1951, as presented in Polubarinova-Kochina 1962, Ch. VII) states that, for steady two-dimensional unconfined seepage through a rectangular aquifer between two reservoirs, the exact free-boundary solution carries exactly the Dupuit discharge, whether or not a seepage face is present.

Let $K>0$ be the hydraulic conductivity of a homogeneous isotropic aquifer on the impermeable base $z=0$, occupying $0<x<L$. The upstream reservoir has level $H_1$ at $x=0$, and the downstream reservoir has level $H_2$ at $x=L$, with $0\leq{H_2}<H_1$. Suppose the flow domain is

$$\Omega=\{(x,z):0<x<L,\ 0<z<\eta(x)\},$$

with the free surface $\eta$ continuous on $[0,L]$, piecewise $C^1$, and satisfying $\eta(0)=H_1$ and $\eta(L)\geq{H_2}$. Suppose the hydraulic head $\varphi$ is harmonic in $\Omega$ and $C^1$ up to the boundary except at finitely many corner points, with bounded integrable traces. Assume the boundary conditions:

- $\varphi=H_1$ on $x=0$;
- $\varphi=H_2$ on $x=L$ for $0<z<H_2$;
- $\varphi=z$ on the seepage face $x=L$ for $H_2<z<\eta(L)$;
- $\partial_z\varphi=0$ on $z=0$;
- $\varphi=z$ and zero normal flux on $z=\eta(x)$.

Charny (1951, as presented in Polubarinova-Kochina 1962, Ch. VII) states that the Darcy discharge per unit width is then independent of $x$ and equals Dupuit's value exactly:

$$q=-K\int_0^{\eta(x)}\partial_x\varphi(x,z)\,dz=\frac{K\left(H_1^2-H_2^2\right)}{2L}.$$

## Depends on

- [Darcy law with intrinsic permeability and hydraulic head](../../../../Physics/fluid-mechanics/porous-media/flow-in-porous-media/darcy-law-with-intrinsic-permeability-and-hydraulic-head.md)

## Proof depends on

- [Darcy law with intrinsic permeability and hydraulic head](../../../../Physics/fluid-mechanics/porous-media/flow-in-porous-media/darcy-law-with-intrinsic-permeability-and-hydraulic-head.md)

## Sources

- I. A. Charny, A rigorous derivation of Dupuit's formula for unconfined seepage with seepage surface, *Doklady Akademii Nauk SSSR* 79 (1951), the note beginning on p. 937, for the exact discharge formula and its independence of the seepage face (not read; unverified).
- P. Ya. Polubarinova-Kochina, *Theory of Ground Water Movement*, translated by J. M. R. De Wiest, Princeton University Press (1962), Chapter VII, on seepage through a rectangular dam with a seepage face, which presents Dupuit's discharge formula and Charny's proof that it is exact, for the setup and the discharge formula (not read; unverified).
