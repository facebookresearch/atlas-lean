# Kuo's beta-plane barotropic instability criterion

A zonal jet in a nondivergent barotropic fluid on a $\beta$-plane channel can have an exponentially growing normal mode only if the meridional gradient of basic absolute vorticity, $\beta-U''$, changes sign inside the channel.

## Statement

Let $y_1<y_2$ and consider inviscid, nondivergent barotropic flow on a $\beta$-plane, with Coriolis parameter $f=f_0+\beta y$ for real constants $f_0$ and $\beta$, in the channel $y_1\le y\le y_2$ bounded by rigid zonal walls. Let the basic zonal flow be $U\in C^2([y_1,y_2];\mathbb{R})$; its absolute vorticity $f_0+\beta y-U'(y)$ has meridional gradient $\beta-U''(y)$. A normal mode has perturbation streamfunction $\operatorname{Re}[\phi(y)e^{ik(x-ct)}]$ with wavenumber $k>0$, complex phase speed $c=c_r+ic_i$ and amplitude $\phi\in C^2([y_1,y_2];\mathbb{C})$ satisfying the Rayleigh–Kuo problem

$$
(U-c)\left(\phi''-k^2\phi\right)+\left(\beta-U''\right)\phi=0\quad\text{on }[y_1,y_2],\qquad\phi(y_1)=\phi(y_2)=0.
$$

If for some $k>0$ there are $c$ with $c_i\neq0$ and a solution $\phi\not\equiv0$, then there are points $y_+,y_-\in(y_1,y_2)$ with

$$
\beta-U''(y_+)>0>\beta-U''(y_-),
$$

and hence $\beta-U''(y_s)=0$ for some $y_s\in(y_1,y_2)$. Equivalently, if $\beta-U''\ge0$ on $[y_1,y_2]$ or $\beta-U''\le0$ on $[y_1,y_2]$, the flow has no exponentially growing normal mode. For $\beta=0$ this is Rayleigh's inflection-point criterion.

The proof divides by $U-c$, multiplies by $\bar\phi$ and integrates by parts; the imaginary part gives $c_i\int_{y_1}^{y_2}(\beta-U'')|\phi|^2|U-c|^{-2}\,dy=0$. If $\beta-U''$ had one sign, this would force $(\beta-U'')\phi\equiv0$, hence $\phi''-k^2\phi=0$ with zero boundary values, so $\phi\equiv0$.

## Depends on

- [Rayleigh's inflection-point criterion](../../../Physics/fluid-mechanics/rotational-fluid-motion/rayleigh-s-inflection-point-criterion.md)
- [Solved and product forms of the Rossby dispersion relation agree](../rossby-waves/rossby-dispersion-iff.md)

## Proof depends on

None.

## Sources

- H.-L. Kuo, *Dynamic instability of two-dimensional nondivergent flow in a barotropic atmosphere*, Journal of Meteorology 6 (1949).
- Lord Rayleigh, *On the stability, or instability, of certain fluid motions*, Proceedings of the London Mathematical Society 11 (1880).
- J. Pedlosky, *Geophysical Fluid Dynamics*, 2nd ed., Springer (1987).
- G. K. Vallis, *Atmospheric and Oceanic Fluid Dynamics: Fundamentals and Large-Scale Circulation*, 2nd ed., Cambridge University Press (2017).
