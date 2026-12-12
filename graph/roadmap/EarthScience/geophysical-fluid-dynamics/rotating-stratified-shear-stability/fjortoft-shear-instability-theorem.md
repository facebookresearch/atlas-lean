# Fjørtoft's shear instability theorem

An exponentially growing normal mode of a zonal jet on a $\beta$-plane channel requires that $(U-U_s)(\beta-U'')$ be positive somewhere, where $U_s$ is the basic velocity at a zero of $\beta-U''$, which sharpens the Rayleigh–Kuo criterion.

## Statement

Let $y_1<y_2$, $\beta\in\mathbb{R}$ and $U\in C^2([y_1,y_2];\mathbb{R})$ describe inviscid, nondivergent barotropic zonal flow on a $\beta$-plane channel with rigid walls at $y=y_1$ and $y=y_2$, and let normal modes with wavenumber $k>0$, complex phase speed $c=c_r+ic_i$ and amplitude $\phi\in C^2([y_1,y_2];\mathbb{C})$ satisfy the Rayleigh–Kuo problem

$$
(U-c)\left(\phi''-k^2\phi\right)+\left(\beta-U''\right)\phi=0\quad\text{on }[y_1,y_2],\qquad\phi(y_1)=\phi(y_2)=0.
$$

Suppose that for some $k>0$ there are $c$ with $c_i\neq0$ and a solution $\phi\not\equiv0$. Then for every real constant $\gamma$ there is $y\in(y_1,y_2)$ with

$$
\left(U(y)-\gamma\right)\left(\beta-U''(y)\right)>0.
$$

In particular, for every $y_s\in(y_1,y_2)$ with $\beta-U''(y_s)=0$ (such a point exists by Kuo's criterion) and $U_s=U(y_s)$, there is $y\in(y_1,y_2)$ with $(U(y)-U_s)(\beta-U''(y))>0$. For $\beta=0$ this is Fjørtoft's condition that $U''(U-U_s)<0$ somewhere. Taking $\gamma>\max U$ and $\gamma<\min U$ recovers Kuo's criterion, so the theorem strengthens it.

The proof combines the real and imaginary parts of the identity obtained by multiplying the equation by $\bar\phi/(U-c)$ and integrating: they give $\int_{y_1}^{y_2}(\beta-U'')(U-\gamma)|\phi|^2|U-c|^{-2}\,dy=\int_{y_1}^{y_2}\left(|\phi'|^2+k^2|\phi|^2\right)dy>0$ for every real $\gamma$.

## Depends on

- [Kuo's beta-plane barotropic instability criterion](kuo-barotropic-instability-criterion.md)
- [Rayleigh's inflection-point criterion](../../../Physics/fluid-mechanics/rotational-fluid-motion/rayleigh-s-inflection-point-criterion.md)

## Proof depends on

- [Kuo's beta-plane barotropic instability criterion](kuo-barotropic-instability-criterion.md)

## Sources

- R. Fjørtoft, *Application of integral theorems in deriving criteria of stability for laminar flows and for the baroclinic circular vortex*, Geofysiske Publikasjoner 17 (1950).
- H.-L. Kuo, *Dynamic instability of two-dimensional nondivergent flow in a barotropic atmosphere*, Journal of Meteorology 6 (1949).
- P. G. Drazin and W. H. Reid, *Hydrodynamic Stability*, 2nd ed., Cambridge University Press (2004).
- G. K. Vallis, *Atmospheric and Oceanic Fluid Dynamics: Fundamentals and Large-Scale Circulation*, 2nd ed., Cambridge University Press (2017).
