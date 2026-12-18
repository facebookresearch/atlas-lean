# Hashin–Shtrikman Bounds on Effective Conductivity

The effective conductivity of any isotropic two-phase composite in three dimensions lies between the two Hashin–Shtrikman bounds, which depend only on the phase conductivities and volume fractions and are attained by coated-sphere assemblages, so they are optimal.

Let $0<\sigma_1<\sigma_2$ and let $Y=[0,1)^3$. Let $\chi:\mathbb{R}^3\to\{0,1\}$ be a measurable $\mathbb{Z}^3$-periodic indicator of phase $2$ with volume fraction $f_2=\int_Y\chi\in[0,1]$ and $f_1=1-f_2$, and let $\sigma(y)=\sigma_1(1-\chi(y))+\sigma_2\chi(y)$. The effective conductivity tensor $\sigma^*$ is the symmetric matrix defined by

$$
\xi^{\mathsf T}\sigma^*\xi=\min_{\phi\in H^1_{\mathrm{per}}(Y)}\int_Y\sigma(y)\,|\xi+\nabla\phi(y)|^2\,dy\qquad(\xi\in\mathbb{R}^3).
$$

Suppose the composite is isotropic, $\sigma^*=\sigma_{\mathrm{eff}}I$. Then

$$
\sigma_1+\frac{f_2}{\dfrac{1}{\sigma_2-\sigma_1}+\dfrac{f_1}{3\sigma_1}}\ \le\ \sigma_{\mathrm{eff}}\ \le\ \sigma_2+\frac{f_1}{\dfrac{1}{\sigma_1-\sigma_2}+\dfrac{f_2}{3\sigma_2}} .
$$

The bounds are optimal: for every $f_2\in[0,1]$ the lower bound equals the effective conductivity of the Hashin assemblage of spheres of phase $2$ coated by phase $1$, and the upper bound that of spheres of phase $1$ coated by phase $2$, and each value is the limit of effective conductivities of isotropic periodic composites with volume fraction $f_2$. The lower bound coincides with the Maxwell Garnett formula

$$
\sigma_{\mathrm{MG}}=\sigma_1\,\frac{\sigma_2+2\sigma_1+2f_2(\sigma_2-\sigma_1)}{\sigma_2+2\sigma_1-f_2(\sigma_2-\sigma_1)} .
$$

## Context

The Hashin–Shtrikman bounds are the sharp benchmark for effective-medium approximations of conductivity, permittivity and diffusivity in composites, porous electrodes and mixed-phase materials, and the Maxwell Garnett formula is the corresponding dilute-inclusion mixing rule.

## Depends on

None.

## Proof depends on

None.

## Expansion

One proof uses the Hashin–Shtrikman variational principle: for a reference medium $\sigma_0$ and a periodic polarization field $\tau=(\sigma-\sigma_0)(\xi+\nabla\phi)$, the energy is bounded by a functional of $\tau$ involving the periodic Green operator $\Gamma_0$ of $\nabla\cdot\sigma_0\nabla$; choosing $\sigma_0=\sigma_1$ (lower) or $\sigma_0=\sigma_2$ (upper) and restricting to piecewise constant trial polarizations gives the bounds, with isotropy used to evaluate the average of $\Gamma_0$ as $1/(3\sigma_0)$. An alternative uses the translation method or Bergman–Milton analytic representations. Optimality is verified by solving the coated-sphere problem exactly with a linear field outside and the potential $Ar+B/r^2$ in the coating, showing that the coated sphere does not perturb a matched homogeneous medium, and filling space with a polydisperse family. The Maxwell Garnett identity is the algebraic simplification of the lower bound using $f_1=1-f_2$. Prerequisites are periodic homogenization of divergence-form operators, the periodic Green operator and its Fourier symbol, and the space-filling coated-sphere construction with approximation by periodic geometries.

## Sources

- [Z. Hashin, S. Shtrikman, A variational approach to the theory of the effective magnetic permeability of multiphase materials, J. Appl. Phys. 33 (1962) 3125–3131](https://doi.org/10.1063/1.1728579)
- [J. C. Maxwell Garnett, Colours in metal glasses and in metallic films, Phil. Trans. R. Soc. Lond. A 203 (1904) 385–420](https://doi.org/10.1098/rsta.1904.0024)
