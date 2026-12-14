# External and internal Rossby radii of deformation

We define the external (barotropic) Rossby radius $L_D = \sqrt{gH}/\lvert f\rvert$ and, for uniform stratification $N$ in a layer of depth $H$, the internal (baroclinic) radii $L_n = NH/(n\pi\lvert f\rvert)$: horizontal scales at which rotation and gravitational or buoyancy restoring forces are comparable for the corresponding mode.

Let $f \neq 0$, $g > 0$, $H > 0$ and constant $N > 0$. For a homogeneous layer of depth $H$ with a free surface, the **external deformation radius** is defined with the shallow-water gravity-wave speed $c_0 = \sqrt{gH}$ as

$$
L_D = \frac{\sqrt{gH}}{\lvert f\rvert}.
$$

For a hydrostatic Boussinesq fluid of uniform $N$ between a flat bottom $z = 0$ and a rigid lid $z = H$ (which removes the external mode), linear vertical modes $\tilde w(z)$ with separation speed $c > 0$ satisfy $\tilde w'' + (N^2/c^2)\tilde w = 0$ with $\tilde w(0) = \tilde w(H) = 0$; the eigenpairs are $\tilde w_n = \sin(n\pi z/H)$ and $c_n = NH/(n\pi)$ for integers $n \ge 1$. The **internal deformation radii** are defined as

$$
L_n = \frac{c_n}{\lvert f\rvert} = \frac{NH}{n\pi\lvert f\rvert}, \qquad n \ge 1,
$$

with $L_1$ the first baroclinic radius. With the Burger number of the scale-analysis convention, $\mathrm{Bu} = (NH/(\lvert f\rvert L))^2$, one has $\mathrm{Bu} = (L_d/L)^2 = \pi^2(L_1/L)^2$ for $L_d = NH/\lvert f\rvert$; a modal Burger number defined as $(L_1/L)^2$ differs from it by the factor $\pi^2$. For a reduced-gravity layer of thickness $H$ and reduced gravity $g' > 0$ the analogous radius is $\sqrt{g'H}/\lvert f\rvert$. Within the linear model of a given mode, disturbances much wider than that mode's radius are dominated by rotation, and much narrower ones by gravity or buoyancy.

## Depends on

- [Stable stratification gives a positive squared buoyancy frequency](../../buoyancy-frequency-of-a-stratified-ocean/brunt-vaisala-sq-pos.md)
- [Rossby, Froude, Burger, and Ekman dimensionless numbers](rossby-froude-burger-and-ekman-numbers.md)

## Proof depends on

None.

## Sources

- G. K. Vallis, Atmospheric and Oceanic Fluid Dynamics, 2nd ed., Cambridge University Press (2017), Section 3.8, [DOI:10.1017/9781107588417](https://doi.org/10.1017/9781107588417)
- A. E. Gill, Atmosphere–Ocean Dynamics, Academic Press (1982), Chapter 6, [DOI:10.1016/S0074-6142(08)60031-5](https://doi.org/10.1016/S0074-6142(08)60031-5)
