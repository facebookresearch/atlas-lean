# Howard's semicircle theorem

Every unstable eigenvalue of the Taylor–Goldstein equation for a statically stable parallel shear flow, and in particular of the Rayleigh equation, lies in the closed upper half-disk whose diameter is the range of the basic velocity.

## Statement

Let $z_1<z_2$, let $U\in C^2([z_1,z_2];\mathbb{R})$ be the basic velocity profile and let $N^2\in C([z_1,z_2];\mathbb{R})$ be the squared buoyancy frequency of a parallel flow of an inviscid, non-diffusive Boussinesq fluid between rigid plates at $z=z_1$ and $z=z_2$, and assume static stability, $N^2\ge0$ on $[z_1,z_2]$. Put $U_{\min}=\min_{[z_1,z_2]}U$ and $U_{\max}=\max_{[z_1,z_2]}U$. Let $k>0$ and $c=c_r+ic_i\in\mathbb{C}$ with $c_i>0$, and suppose that $\phi\in C^2([z_1,z_2];\mathbb{C})$, $\phi\not\equiv0$, solves the Taylor–Goldstein problem

$$
(U-c)\left(\phi''-k^2\phi\right)-U''\phi+\frac{N^2}{U-c}\,\phi=0\quad\text{on }[z_1,z_2],\qquad\phi(z_1)=\phi(z_2)=0.
$$

Then

$$
\left(c_r-\frac{U_{\min}+U_{\max}}{2}\right)^2+c_i^2\le\left(\frac{U_{\max}-U_{\min}}{2}\right)^2.
$$

Consequently $U_{\min}<c_r<U_{\max}$ and $c_i\le(U_{\max}-U_{\min})/2$; in particular a flow with constant $U$ has no unstable mode. The case $N^2\equiv0$ is the corresponding statement for the Rayleigh equation of homogeneous inviscid parallel flow.

The proof writes $\phi=(U-c)F$, which turns the equation into $\left((U-c)^2F'\right)'-k^2(U-c)^2F+N^2F=0$; multiplying by $\bar F$ and integrating gives $\int(U-c)^2Q\,dz=\int N^2|F|^2\,dz$ with $Q=|F'|^2+k^2|F|^2$, and combining its real and imaginary parts with $\int(U-U_{\min})(U-U_{\max})Q\,dz\le0$ yields the inequality.

## Depends on

- [Miles–Howard stability theorem](miles-howard-stability-theorem.md)
- [Rayleigh's inflection-point criterion](../../../Physics/fluid-mechanics/rotational-fluid-motion/rayleigh-s-inflection-point-criterion.md)

## Proof depends on

None.

## Sources

- L. N. Howard, *Note on a paper of John W. Miles*, Journal of Fluid Mechanics 10 (1961).
- J. W. Miles, *On the stability of heterogeneous shear flows*, Journal of Fluid Mechanics 10 (1961).
- P. G. Drazin and W. H. Reid, *Hydrodynamic Stability*, 2nd ed., Cambridge University Press (2004).
