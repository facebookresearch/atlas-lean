# Phillips two-layer baroclinic instability and critical vertical shear

In the equal-depth Phillips two-layer quasi-geostrophic model on a $\beta$-plane, baroclinic instability of a uniform vertical shear occurs if and only if the velocity difference between layers strictly exceeds the stabilizing $\beta$-effect threshold $\beta/F$.

Consider the equal-depth ($F_1 = F_2 = F > 0$) [Phillips two-layer QG model](phillips-two-layer-qg-model.md) with $\beta \ge 0$ linearized about uniform zonal winds $U_1, U_2 \in \mathbb{R}$, with mean $\bar{U} = (U_1 + U_2)/2$ and half-shear $U_s = (U_1 - U_2)/2$. Substitute normal modes with $k > 0$, $l \in \mathbb{R}$, and $K^2 = k^2 + l^2 > 0$,

$$
(\psi_1', \psi_2')(x, y, t) = \operatorname{Re}\!\left((\hat{\psi}_1, \hat{\psi}_2)\,e^{i(kx + ly - kct)}\right),
$$

and write $\hat{c} = c - \bar{U}$.

**Dispersion quadratic.** A nontrivial mode exists if and only if $\hat{c}$ satisfies **Phillips's dispersion quadratic**:

$$
K^2(K^2 + 2F)\,\hat{c}^2 + 2\beta(K^2 + F)\,\hat{c} + \beta^2 + U_s^2 K^2(2F - K^2) = 0,
$$

whose quarter-discriminant simplifies identically to

$$
\Delta_4(K) = \beta^2 F^2 - U_s^2 K^4(4F^2 - K^4).
$$

**Short-wave cutoff and mode instability.** Every short wave with $K^2 \ge 2F$ satisfies $\Delta_4(K) \ge \beta^2 F^2 \ge 0$ and is neutrally stable. A mode of wavenumber $K > 0$ is baroclinically unstable ($\operatorname{Im}(c) \neq 0$, i.e., $\Delta_4(K) < 0$) if and only if $K^2 < 2F$ and $U_s^2 K^4(4F^2 - K^4) > \beta^2 F^2$.

**Critical vertical shear.** Since $\max_{K^2 > 0} K^4(4F^2 - K^4) = 4F^4$ (attained uniquely at $K^2 = \sqrt{2}\,F$), an unstable wavenumber exists if and only if

$$
|U_1 - U_2| > \frac{\beta}{F} = 2\beta L_d^2.
$$

For $\beta = 0$, any nonzero shear destabilizes all waves with $0 < K^2 < 2F$; for $\beta > 0$, the threshold $|U_1 - U_2| = \beta/F$ is precisely where the lower- or upper-layer basic PV gradient $\beta \mp F(U_1 - U_2)$ changes sign, realizing the two-layer [Charney–Stern–Pedlosky criterion](charney-stern-pedlosky-instability-criterion.md).

## Depends on

- [Phillips two-layer quasi-geostrophic model](phillips-two-layer-qg-model.md)
- [Charney–Stern–Pedlosky necessary condition for baroclinic instability](charney-stern-pedlosky-instability-criterion.md)

## Proof depends on

- [Phillips two-layer quasi-geostrophic model](phillips-two-layer-qg-model.md)

## Sources

- N. A. Phillips, *Energy transformations and meridional circulations associated with simple baroclinic waves in a two-level, quasi-geostrophic model*, Tellus 6(3) (1954), 273–286, [DOI:10.3402/tellusa.v6i3.8734](https://doi.org/10.3402/tellusa.v6i3.8734).
- G. K. Vallis, *Atmospheric and Oceanic Fluid Dynamics*, 2nd ed., Cambridge University Press (2017), Section 9.6, [DOI:10.1017/9781107588417](https://doi.org/10.1017/9781107588417).
- J. Pedlosky, *Geophysical Fluid Dynamics*, 2nd ed., Springer (1987), Section 7.11, [DOI:10.1007/978-1-4612-4650-3](https://doi.org/10.1007/978-1-4612-4650-3).
