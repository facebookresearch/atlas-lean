# Weierstrass–Enneper representation of minimal surfaces

Every non-planar conformal minimal immersion $X : \Omega \to \mathbb{R}^3$ on a simply connected domain $\Omega \subseteq \mathbb{C}$ is represented up to translation by a holomorphic function $f$ and a meromorphic function $g$ via contour integration, yielding explicit formulas for the induced metric and Gaussian curvature.

Let $\Omega \subseteq \mathbb{C}$ be a connected, simply connected open set, and let $z_0 \in \Omega$.

**Construction from holomorphic data.** Let $f$ be holomorphic and $g$ be meromorphic on $\Omega$ such that $f g^2$ is holomorphic on $\Omega$ and $|f|(1 + |g|^2) > 0$ everywhere on $\Omega$ (equivalently, $f$ vanishes at every pole of $g$ of order $m$ to exact order $2m$, and has no other zeros). Then the map $X : \Omega \to \mathbb{R}^3$ given by

$$X(z) = X(z_0) + \operatorname{Re} \int_{z_0}^z \left(\frac{1}{2} f(\zeta)(1 - g(\zeta)^2),\; \frac{i}{2} f(\zeta)(1 + g(\zeta)^2),\; f(\zeta) g(\zeta)\right) d\zeta$$

is well-defined and is a conformal minimal immersion with induced metric and Gaussian curvature

$$ds^2 = \frac{1}{4} |f|^2 (1 + |g|^2)^2 |dz|^2, \qquad K = -\left(\frac{4 |g'|}{|f| (1 + |g|^2)^2}\right)^2 \le 0.$$

**Converse representation.** Conversely, every non-planar oriented conformal minimal immersion $X : \Omega \to \mathbb{R}^3$ arises in this form for unique $(f, g)$, where $g$ is the stereographic projection from the north pole $(0, 0, 1)$ of the Gauss map $N = (X_x \times X_y)/\|X_x \times X_y\|$.

## Depends on

- [Harmonic position in conformal parameters](../harmonic-position.md)
- [Immersions from holomorphic null data](../null-data.md)
- [Second fundamental form, shape operator, and curvatures of a surface](../../../smooth-embedded-surface-patches/fundamental-forms-and-gauss-bonnet/second-fundamental-form-and-gauss-map.md)

## Proof depends on

- [Harmonic position in conformal parameters](../harmonic-position.md)
- [Immersions from holomorphic null data](../null-data.md)
- [Theorema Egregium](../../../smooth-embedded-surface-patches/fundamental-forms-and-gauss-bonnet/theorema-egregium.md)

## Sources

- R. Osserman, *A Survey of Minimal Surfaces*, 2nd ed., Dover, 1986, §8, Lemma 8.2, and §9, Theorem 9.1.
- T. H. Colding and W. P. Minicozzi II, [*A Course in Minimal Surfaces*](https://doi.org/10.1090/gsm/121), AMS GSM 121, 2011, Ch. 1, §3, pp. 13–17.
