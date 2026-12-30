# Canonical measure of a semipositive metric at a place

Let $K$ be a number field, $X$ a projective variety over $K$ of dimension $d \ge 1$, $v$ a place of $K$, $L$ a line bundle on $X$ and $\lVert \cdot \rVert_v$ a continuous metric on $L$ at $v$. Write $X_v^{\mathrm{an}}$ for the [Berkovich analytification](../../../nonarchimedean-geometry/affinoid-algebras-and-berkovich-spaces/berkovich-spaces/berkovich-analytification-of-schemes.md) of $X_{K_v}$ when $v$ is non-archimedean, and for the complex space $X_\sigma(\mathbb C)$ of a complex embedding $\sigma$ inducing $v$ when $v$ is archimedean. The canonical measure $c_1(L, \lVert \cdot \rVert_v)^d$ is the signed (real-valued) [measure](../../../../MeasureTheory/signed-vector-measures/total-variation-of-scalar-measures/scalar-measure.md) on the [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md) of $X_v^{\mathrm{an}}$ defined as follows.

- *Non-archimedean $v$, metric from a model.* Suppose $\lVert \cdot \rVert_v$ is defined by a line bundle $\mathcal L$ on a normal projective model $\mathcal X$ of $X$ over the ring of integers of $K_v$, with $\mathcal L$ restricting to $L^{\otimes e}$ on $X$ for some integer $e \ge 1$. Let $Y_1, \ldots, Y_r$ be the special fibre's irreducible components, with multiplicities $m_1, \ldots, m_r$, and let $\eta_j$ be the unique point of $X_v^{\mathrm{an}}$ that the [reduction map](../../../nonarchimedean-geometry/formal-models-and-semistable-skeletons/skeletons-and-semistable-models/reduction-map-to-special-fiber.md) sends to the generic point of $Y_j$. Then

$$
c_1(L, \lVert \cdot \rVert_v)^d = \frac{1}{e^d} \sum_{j=1}^{r} m_j \deg_{\mathcal L}(Y_j)\, \delta_{\eta_j},
$$

  where $\deg_{\mathcal L}(Y_j)$ is the degree of $Y_j$ for the restriction of $\mathcal L$ and $\delta_{\eta_j}$ is the Dirac measure at $\eta_j$. This is a signed measure in general, and a positive one when the model metric is semipositive, that is, when the restriction of $\mathcal L$ to the special fibre has nonnegative degree on every curve in it.
- *Non-archimedean $v$, semipositive metric.* If $\lVert \cdot \rVert_v$ is a uniform limit of semipositive model metrics $\lVert \cdot \rVert_n$, then $c_1(L, \lVert \cdot \rVert_v)^d$ is their weak limit: the measure $\mu$ with $\int g\, d\mu_n \to \int g\, d\mu$ for every real continuous function $g$ on $X_v^{\mathrm{an}}$, where $\mu_n = c_1(L, \lVert \cdot \rVert_n)^d$.
- *Archimedean $v$.* If $\lVert \cdot \rVert_v$ is a smooth [hermitian metric](../../../arakelov-geometry/arithmetic-intersection-theory/arithmetic-variety.md), $c_1(L, \lVert \cdot \rVert_v)^d$ is the measure given by the $d$-th power of its [first Chern form](../../../arakelov-geometry/arithmetic-intersection-theory/geometric-degrees-as-integrals-of-chern-forms.md) on the regular locus of $X_\sigma(\mathbb C)$. If $\lVert \cdot \rVert_v$ is a uniform limit of smooth metrics whose first Chern forms are [semipositive](../../../arakelov-geometry/arithmetic-positivity-and-volumes/positivity-of-hermitian-line-bundles.md), it is the weak limit, in the same sense, of their measures.

When $\lVert \cdot \rVert_v$ is semipositive, the canonical measure is positive with total mass $\deg_L(X)$. For an adelic line bundle $\overline L$ it is written $c_1(\overline L)_v^d$.

## Remarks

The source's claims beyond the statement above. For a semipositive metric the limit in the definition exists and does not depend on the approximating sequence (Chambert-Loir, Proposition 2.7 and its proof, pp. 7–8), and the construction extends to integrable metrics, the quotients of two semipositive ones (p. 8). For sections $s_0, \ldots, s_d$ of $L$ that intersect properly on $X$, the local height of $X$ at $v$ with respect to $s_0, \ldots, s_d$ equals the local height of the divisor of $s_0$ with respect to $s_1, \ldots, s_d$ minus the integral of $\log \lVert s_0 \rVert_v$ against the canonical measure (Chambert-Loir, §2.5, p. 6, for model metrics); Yuan states it without proof for the metrics of this page (§3.3, p. 39).

## Depends on

- [Vector measures, including real and complex measures](../../../../MeasureTheory/signed-vector-measures/total-variation-of-scalar-measures/scalar-measure.md)
- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Berkovich analytification of a scheme of locally finite type](../../../nonarchimedean-geometry/affinoid-algebras-and-berkovich-spaces/berkovich-spaces/berkovich-analytification-of-schemes.md)
- [Reduction map to the special fiber](../../../nonarchimedean-geometry/formal-models-and-semistable-skeletons/skeletons-and-semistable-models/reduction-map-to-special-fiber.md)
- [Arithmetic varieties and hermitian vector bundles](../../../arakelov-geometry/arithmetic-intersection-theory/arithmetic-variety.md)
- [Geometric degrees as integrals of first Chern forms](../../../arakelov-geometry/arithmetic-intersection-theory/geometric-degrees-as-integrals-of-chern-forms.md)
- [Positivity of hermitian line bundles](../../../arakelov-geometry/arithmetic-positivity-and-volumes/positivity-of-hermitian-line-bundles.md)

## Proof depends on

- [Geometric degrees as integrals of first Chern forms](../../../arakelov-geometry/arithmetic-intersection-theory/geometric-degrees-as-integrals-of-chern-forms.md)

## Expansion

A good expansion adds pages for:

- Chambert-Loir's convergence theorem for the measures of uniformly convergent semipositive model metrics (Proposition 2.7, pp. 7–8);
- the archimedean counterpart for continuous semipositive metrics (Yuan, §3.1, p. 33);
- the positivity and total mass of the measures (Chambert-Loir, §2.3, p. 5).

## Sources

- Xinyi Yuan, *Big line bundles over arithmetic varieties*, Inventiones Mathematicae 173 (2008), no. 3, 603–649, doi:10.1007/s00222-008-0127-9 (not read; unverified); read in arXiv:math/0612424v2: §3.1, p. 33, and §3.3, pp. 39–40. <https://arxiv.org/abs/math/0612424v2>
- Antoine Chambert-Loir, *Mesures et équidistribution sur les espaces de Berkovich*, Journal für die reine und angewandte Mathematik 595 (2006), 215–235, doi:10.1515/CRELLE.2006.049 (not read; unverified); read in arXiv:math/0304023v3: §2.2, pp. 4–5, §2.3, Definition 2.4, p. 5, §2.5, p. 6, and §2.6, Proposition 2.7 with its proof, pp. 7–8. <https://arxiv.org/abs/math/0304023v3>
- J.-B. Bost, H. Gillet and C. Soulé, *Heights of projective varieties and positive Green forms*, Journal of the American Mathematical Society 7 (1994), 903–1027, credited by Chambert-Loir (§2.5, p. 6) for the local height formula of model metrics (not read; unverified).
- E. Bedford and B. A. Taylor, *A new capacity for plurisubharmonic functions*, Acta Mathematica 149 (1982), 1–40, and J.-P. Demailly, *Mesures de Monge–Ampère et caractérisation géométrique des variétés algébriques affines*, Mémoires de la Société Mathématique de France (N.S.), 1985, 1–125, both credited by Yuan for the archimedean measures (not read; unverified).
