# Worked capstone: Berkovich skeleton of the plane line and the Gauss point

Identifying $L = V(x + y + 1) \subset \mathbb{G}_{m,K}^2$ with $\mathbb{P}_K^1 \setminus \{0, 1, \infty\}$, tropicalization restricts to an isometry from the minimal Berkovich skeleton onto the three rays of $\operatorname{trop}(L)$, sending the Gauss point $\zeta_{0,1}$ to $(0, 0)$.

Let $(K, |\cdot|)$ be a complete algebraically closed nontrivially valued non-Archimedean field with valuation $v = -\log|\cdot|$, and identify the plane line $L = V(x + y + 1) \subset \mathbb{G}_{m,K}^2$ with $U = \mathbb{P}_K^1 \setminus \{0, 1, \infty\}$ via the isomorphism $t \mapsto (-t, t - 1)$ (so $x = -t$ and $y = t - 1$, ensuring $x, y \in K^\times$ precisely for $t \notin \{0, 1, \infty\}$).

Let $\Sigma = \Sigma(\mathbb{P}_K^1, \{0, 1, \infty\}) \subset U^{\mathrm{an}}$ be the minimal Berkovich skeleton, consisting of the Gauss point $\zeta_{0,1}$ and the three open rays $(\zeta_{0,1}, 0)$, $(\zeta_{0,1}, 1)$, and $(\zeta_{0,1}, \infty)$ parameterized by $s \in (0, \infty)$ via $\zeta_{0, e^{-s}}$, $\zeta_{1, e^{-s}}$, and $\zeta_{0, e^s}$. Then the Berkovich tropicalization $\operatorname{trop}(z) = (-\log|t|_z, -\log|t - 1|_z)$ satisfies:

1. (**Gauss point to trivalent vertex.**) At $\zeta_{0, 1}$, $|t|_{\zeta_{0,1}} = |t - 1|_{\zeta_{0,1}} = 1$, so $\operatorname{trop}(\zeta_{0,1}) = (0, 0)$.
2. (**Isometric correspondence of rays.**) For every $s > 0$:

$$\operatorname{trop}(\zeta_{0, e^{-s}}) = (s, 0) \in R_3, \qquad \operatorname{trop}(\zeta_{1, e^{-s}}) = (0, s) \in R_2, \qquad \operatorname{trop}(\zeta_{0, e^{s}}) = (-s, -s) \in R_1.$$

3. (**Retraction compatibility.**) $\operatorname{trop} : U^{\mathrm{an}} \to \operatorname{trop}(L)$ factors as the canonical Berkovich retraction $\tau : U^{\mathrm{an}} \to \Sigma$ followed by this piecewise-linear unimodular isometry $\Sigma \xrightarrow{\sim} \operatorname{trop}(L)$.

## Depends on

- [Berkovich affine line and projective line](../affinoid-algebras-and-berkovich-spaces/berkovich-spaces/berkovich-affine-and-projective-line.md)
- [Berkovich classification of points (Types I–IV) on the projective line](../affinoid-algebras-and-berkovich-spaces/berkovich-spaces/classification-of-points-on-berkovich-projective-line.md)
- [Minimal canonical skeleton of a punctured Berkovich curve](../formal-models-and-semistable-skeletons/skeletons-and-semistable-models/minimal-skeleton-of-a-berkovich-curve.md)
- [Tropicalization map from Berkovich analytification](tropicalization-map-from-berkovich-analytification.md)
- [Worked capstone: tropicalization of the plane line $x + y + 1 = 0$](plane-line-tropicalization-capstone.md)

## Proof depends on

- [Minimal canonical skeleton of a punctured Berkovich curve](../formal-models-and-semistable-skeletons/skeletons-and-semistable-models/minimal-skeleton-of-a-berkovich-curve.md)
- [Faithful tropicalization of Berkovich curve skeletons](faithful-tropicalization-of-berkovich-curve-skeletons.md)
- [Worked capstone: exact balancing of the tropical plane line](plane-line-exact-balancing-verification.md)

## Sources

- Matthew Baker, Sam Payne, and Joseph Rabinoff, *Nonarchimedean geometry, tropicalization, and metrics on curves*, Algebraic Geometry 3 (2016), no. 1, 63–105 ([doi:10.14231/AG-2016-004](https://doi.org/10.14231/AG-2016-004)), Theorems 5.20 and 5.21 and Remark 5.6, pp. 90 and 96–98.
- Sam Payne, *Analytification is the limit of all tropicalizations*, Mathematical Research Letters 16 (2009), no. 3, 543–556 ([doi:10.4310/MRL.2009.v16.n3.a13](https://doi.org/10.4310/MRL.2009.v16.n3.a13)), Example 2.3, p. 546.
