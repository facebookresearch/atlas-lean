# Stone–Hoskins symmetric instability criterion

A statically stable baroclinic zonal flow in thermal wind balance is unstable to along-flow-independent (symmetric) disturbances exactly when $fq<0$, where $q$ is its Ertel potential vorticity. For a uniformly sheared flow this is equivalent to $\mathrm{Ri}<1$.

Consider an inviscid, non-diffusive Boussinesq fluid on an $f$-plane, $f\neq0$. The basic state is a steady zonal flow $U(y,z)$ with buoyancy $B(y,z)$, in thermal wind balance $f\,\partial_zU=-\partial_yB$, with uniform gradients. Define

$$
F^2=f\big(f-\partial_yU\big),\qquad S^2=\partial_yB=-f\,\partial_zU,\qquad N^2=\partial_zB>0.
$$

The Ertel potential vorticity of the basic state is

$$
q=\big(f-\partial_yU\big)N^2+\partial_zU\,\partial_yB,\qquad\text{so that}\qquad fq=F^2N^2-S^4.
$$

Linearize about the basic state for disturbances independent of $x$, with meridional streamfunction $\psi$ (so $v=-\partial_z\psi$ and $w=\partial_y\psi$). Then

$$
\partial_t^2\nabla^2\psi+N^2\partial_y^2\psi-2S^2\partial_y\partial_z\psi+F^2\partial_z^2\psi=0,
$$

and plane-wave solutions $\psi\propto e^{i(ly+mz)+\sigma t}$ with $(l,m)\neq(0,0)$ obey

$$
\sigma^2=-\frac{N^2l^2-2S^2lm+F^2m^2}{l^2+m^2}.
$$

1. (Hoskins' criterion.) An exponentially growing symmetric mode exists if and only if $fq<0$.

2. (Maximal growth rate.) The supremum of $\sigma^2$ over all wavevectors is $-\lambda_{\min}$, where $\lambda_{\min}$ is the smaller eigenvalue of the matrix with rows $(N^2,-S^2)$ and $(-S^2,F^2)$:

    $$
    \sigma_{\max}^2=\sqrt{\Big(\frac{N^2-F^2}{2}\Big)^2+S^4}-\frac{N^2+F^2}{2}.
    $$

    It is attained exactly by wavevectors $(l,m)$ parallel to the eigenvector of $\lambda_{\min}$. The phase lines and the parcel displacements are perpendicular to that eigenvector, along the most unstable slantwise direction.

3. (Uniform vertical shear.) For $U=\Lambda z$ with Richardson number $\mathrm{Ri}=N^2/\Lambda^2$, one has $fq=f^2N^2(1-\mathrm{Ri}^{-1})$. Symmetric instability therefore occurs if and only if $\mathrm{Ri}<1$. When $N^2\gg f^2$, $\sigma_{\max}\approx|f|(\mathrm{Ri}^{-1}-1)^{1/2}$.

4. (Stone's comparison.) In the non-geostrophic Eady problem with uniform shear between rigid lids, Stone compared the maximal growth rates of symmetric, baroclinic (Eady) and Kelvin–Helmholtz-type disturbances. Symmetric instability grows fastest for $1/4<\mathrm{Ri}<\mathrm{Ri}_c$, with $\mathrm{Ri}_c\approx0.95$. Baroclinic instability grows fastest for $\mathrm{Ri}>\mathrm{Ri}_c$, and shear instability for $\mathrm{Ri}<1/4$.

## Depends on

- [Thermal wind from hydrostatic and geostrophic balance](../../geophysical-fluid-dynamics/thermal-wind-balance/thermal-wind-of-hydrostatic.md)
- [Ertel's potential vorticity theorem](../../geophysical-fluid-dynamics/potential-vorticity-and-baroclinic-instability/ertel-potential-vorticity-conservation.md)
- [Eady model of baroclinic instability and short-wave cutoff](../../geophysical-fluid-dynamics/potential-vorticity-and-baroclinic-instability/eady-baroclinic-instability-dispersion.md)

## Proof depends on

- [Thermal wind from hydrostatic and geostrophic balance](../../geophysical-fluid-dynamics/thermal-wind-balance/thermal-wind-of-hydrostatic.md)
- [Eady model of baroclinic instability and short-wave cutoff](../../geophysical-fluid-dynamics/potential-vorticity-and-baroclinic-instability/eady-baroclinic-instability-dispersion.md)

## Sources

- P. H. Stone, On non-geostrophic baroclinic stability, *Journal of the Atmospheric Sciences* 23 (1966), pp. 390-400, [DOI:10.1175/1520-0469(1966)023<0390:ongbs>2.0.co;2](https://doi.org/10.1175/1520-0469(1966)023<0390:ongbs>2.0.co;2).
- B. J. Hoskins, The role of potential vorticity in symmetric stability and instability, *Quarterly Journal of the Royal Meteorological Society* 100 (1974), pp. 480-482, [DOI:10.1002/qj.49710042520](https://doi.org/10.1002/qj.49710042520).
- G. K. Vallis, *Atmospheric and Oceanic Fluid Dynamics*, 2nd ed., Cambridge University Press, 2017, [DOI:10.1017/9781107588417](https://doi.org/10.1017/9781107588417).
