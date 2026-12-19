# Kirchhoff's law of thermal radiation in local thermodynamic equilibrium

**Theorem.** Where matter is in local thermodynamic equilibrium at temperature $T$, its thermal source function is the Planck radiance, $j_\nu = k_\nu B_\nu(T)$; an isothermal nonscattering layer of optical thickness $\tau$ then has emissivity equal to absorptivity, both $1 - e^{-\tau}$, and reciprocal opaque bodies satisfy $\varepsilon_\nu = \alpha_\nu$.

Let $\nu > 0$ be a frequency and $B_\nu(T)$ the Planck radiance. Along a ray with path coordinate $s$, let the radiance $I_\nu(s)$ obey the nonscattering transfer equation

$$
\frac{dI_\nu}{ds} = -k_\nu(s)\,I_\nu + j_\nu(s),
$$

with continuous effective absorption coefficient $k_\nu \ge 0$ (true absorption net of stimulated emission) and emission coefficient $j_\nu \ge 0$. The source function $S_\nu = j_\nu/k_\nu$ is defined only where $k_\nu > 0$.

**Equilibrium.** Inside an isothermal enclosure in full thermodynamic equilibrium at $T$, the radiation field is homogeneous, isotropic and equal to $B_\nu(T)$. Then $dI_\nu/ds = 0$ with $I_\nu = B_\nu(T)$, so $j_\nu = k_\nu B_\nu(T)$ for any medium in the enclosure. For an opaque body made of reciprocal media, with directional absorptivity $\alpha_\nu$ and reflectivity $1 - \alpha_\nu$ in a given direction and polarization, detailed balance with the reciprocal optical mode gives emitted radiance $\varepsilon_\nu B_\nu(T)$ with $\varepsilon_\nu = \alpha_\nu$.

**Local thermodynamic equilibrium (LTE).** When collisions keep the molecular level populations at their Boltzmann values for the local kinetic temperature $T(s)$, the ratio of emission to effective absorption depends only on the matter, and the equilibrium relation persists pointwise: $j_\nu(s) = k_\nu(s)\,B_\nu(T(s))$ and $S_\nu = B_\nu(T(s))$ wherever $k_\nu > 0$, even though the radiation field itself is far from $B_\nu$.

**Isothermal slab.** For constant $k_\nu > 0$ and $T$ over a path of length $L > 0$, with $\tau = k_\nu L > 0$, the [explicit solution of the transfer equation](../../radiative-transfer-without-scattering/explicit-form.md) under LTE gives

$$
I_\nu(L) = I_\nu(0)\,e^{-\tau} + B_\nu(T)\,(1 - e^{-\tau}).
$$

The slab absorbs the fraction $\alpha_\nu = 1 - e^{-\tau}$ of the incident radiance and emits $\varepsilon_\nu B_\nu(T)$ with $\varepsilon_\nu = 1 - e^{-\tau}$, so $\varepsilon_\nu = \alpha_\nu \in (0, 1)$. This slab result needs no assumption about surfaces. LTE is a good approximation for thermal infrared bands in the troposphere and stratosphere and fails at high altitudes, where collisions are too infrequent to keep level populations thermal.

## Depends on

- [Explicit solution of the nonscattering transfer equation](../../radiative-transfer-without-scattering/explicit-form.md)

## Proof depends on

- [Explicit solution of the nonscattering transfer equation](../../radiative-transfer-without-scattering/explicit-form.md)

## Sources

- R. M. Goody and Y. L. Yung, Atmospheric Radiation: Theoretical Basis, 2nd ed., Oxford University Press (1989), Sections 2.2.1–2.2.4, [DOI:10.1093/oso/9780195051346.001.0001](https://doi.org/10.1093/oso/9780195051346.001.0001)
- G. W. Petty, A First Course in Atmospheric Radiation, 2nd ed., Sundog Publishing (2006), Sections 6.2.3 and 8.1–8.2
