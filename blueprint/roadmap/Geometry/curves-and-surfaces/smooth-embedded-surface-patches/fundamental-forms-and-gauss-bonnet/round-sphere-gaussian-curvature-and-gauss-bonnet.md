# Curvature, area, and Gauss–Bonnet on the round 2-sphere of radius R

On the round 2-sphere $S^2(R) = \{x \in \mathbb{R}^3 : \|x\| = R\}$ of radius $R > 0$, the Gaussian curvature is identically $K = 1/R^2$, the surface area is $4\pi R^2$, and the total Gaussian curvature integral equals $4\pi = 2\pi\chi(S^2)$, independently of $R$.

Let $R > 0$ and endow $S^2(R) \subset \mathbb{R}^3$ with the induced metric $I$ and outward unit normal $N(x) = x/R$. On the spherical coordinate patch $(\theta, \phi) \in (0, \pi) \times (0, 2\pi)$ given by

$$X(\theta, \phi) = R(\sin\theta\cos\phi, \sin\theta\sin\phi, \cos\theta),$$

we compute:

**First fundamental form and area.** $E = R^2$, $F = 0$, $G = R^2 \sin^2\theta$, and the area element is $dA = R^2 \sin\theta\,d\theta\,d\phi$. Integrating over $(0, \pi) \times (0, 2\pi)$ (whose complement is a meridian of measure zero) gives

$$\mathrm{Area}(S^2(R)) = \int_0^{2\pi} \int_0^{\pi} R^2 \sin\theta\,d\theta\,d\phi = 4\pi R^2.$$

**Second fundamental form and Gaussian curvature.** Since $dN_x = (1/R)\mathrm{Id}_{T_x S^2(R)}$, the shape operator is $S_x = -(1/R)\mathrm{Id}$, with principal curvatures $\kappa_1 = \kappa_2 = -1/R$ (or $+1/R$ for inward normal), giving constant Gaussian curvature $K = \kappa_1 \kappa_2 = 1/R^2$ (also verified intrinsically by Theorema Egregium: $K = -(R^2 \sin\theta)^{-1}\partial_\theta(\cos\theta) = 1/R^2$).

**Gauss–Bonnet scale invariance.** Integrating $K$ against $dA$ gives

$$\iint_{S^2(R)} K\,dA = \frac{1}{R^2} \cdot 4\pi R^2 = 4\pi = 2\pi \chi(S^2),$$

confirming the global Gauss–Bonnet theorem with $\chi(S^2) = 2$ and exact cancellation of $R$.

## Depends on

- [First fundamental form of an embedded surface](first-fundamental-form-of-a-surface.md)
- [Second fundamental form, shape operator, and curvatures of a surface](second-fundamental-form-and-gauss-map.md)
- [Global Gauss–Bonnet theorem for closed surfaces](global-gauss-bonnet-theorem.md)
- [Round Sphere Metric](../../../riemannian-geometry/conformal-classes-of-riemannian-metrics/round-sphere-metric.md)

## Proof depends on

- [First fundamental form of an embedded surface](first-fundamental-form-of-a-surface.md)
- [Second fundamental form, shape operator, and curvatures of a surface](second-fundamental-form-and-gauss-map.md)
- [Theorema Egregium](theorema-egregium.md)
- [Global Gauss–Bonnet theorem for closed surfaces](global-gauss-bonnet-theorem.md)

## Sources

- M. P. do Carmo, [*Differential Geometry of Curves and Surfaces*](https://store.doverpublications.com/products/9780486806990), Prentice-Hall, 1976 (rev. 2nd ed., Dover, 2016), §§3-2 and 4-5.
- A. Pressley, [*Elementary Differential Geometry*](https://doi.org/10.1007/978-1-84882-891-9), 2nd ed., Springer, 2010, Chs. 8 and 13.
