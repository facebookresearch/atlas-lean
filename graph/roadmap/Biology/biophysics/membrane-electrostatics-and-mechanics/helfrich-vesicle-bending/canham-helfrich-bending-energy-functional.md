# Canham–Helfrich bending energy functional for lipid bilayers

The Canham–Helfrich functional models the curvature elastic energy of a fluid lipid bilayer surface in $\mathbb{R}^3$ as a surface integral quadratic in the mean curvature relative to a spontaneous curvature $c_0$, plus a linear Gaussian-curvature contribution.

**Definition.** The page assumes a compact, oriented, $C^2$ smoothly immersed surface $\Sigma \subset \mathbb{R}^3$ (a closed lipid vesicle when $\partial\Sigma = \emptyset$) equipped with a chosen continuous unit normal field $\mathbf{n}$ (the outward unit normal when $\Sigma$ is a closed embedded surface), area element $dA$, principal curvatures $\kappa_1, \kappa_2$ with respect to the shape operator $S(v) = -D_v \mathbf{n}$ (so a round sphere of radius $R > 0$ with outward normal has $\kappa_1 = \kappa_2 = -1/R$), mean curvature $H = \frac{1}{2}(\kappa_1 + \kappa_2)$, and Gaussian curvature $K = \kappa_1 \kappa_2$.

Fix bending rigidity $\kappa > 0$, Gaussian curvature modulus $\bar\kappa \in \mathbb{R}$, and spontaneous curvature $c_0 \in \mathbb{R}$. The **Canham–Helfrich bending energy** of $\Sigma$ is

$$
F_{\mathrm{CH}}[\Sigma] = \int_\Sigma \left[ \frac{\kappa}{2}\bigl(2H + c_0\bigr)^2 + \bar\kappa K \right] dA.
$$

For a closed vesicle enclosing signed volume $V[\Sigma]$ with surface area $A[\Sigma]$, surface tension multiplier $\lambda \in \mathbb{R}$, and osmotic pressure difference $p = p_{\mathrm{out}} - p_{\mathrm{in}} \in \mathbb{R}$, the constrained vesicle free energy is $F[\Sigma] = F_{\mathrm{CH}}[\Sigma] + \lambda A[\Sigma] + p V[\Sigma]$.

## Depends on

- [Mean curvature of a level set](../../../../Geometry/differential-geometry/curves-and-surfaces/surfaces-and-hypersurfaces/curvature-of-hypersurfaces/curvature-of-regular-level-sets/level-set-mean-curvature.md)
- [Second fundamental form of a level set](../../../../Geometry/differential-geometry/curves-and-surfaces/surfaces-and-hypersurfaces/curvature-of-hypersurfaces/curvature-of-regular-level-sets/level-set-second-fundamental-form.md)

## Proof depends on

None.

## Sources

- W. Helfrich, "Elastic properties of lipid bilayers: theory and possible experiments", *Zeitschrift für Naturforschung C* 28 (1973), 693–703, Eqs. (12), (27), and (30), [doi:10.1515/znc-1973-11-1209](https://doi.org/10.1515/znc-1973-11-1209).
- Z.-C. Tu and Z.-C. Ou-Yang, "Elastic theory of low-dimensional continua and its applications in bio- and nano-structures", *Journal of Computational and Theoretical Nanoscience* 5 (2008), 422–448, Eqs. (56) and (76), [doi:10.1166/jctn.2008.2484](https://doi.org/10.1166/jctn.2008.2484) ([arXiv:0706.0001v2](https://arxiv.org/abs/0706.0001v2)).
- P. B. Canham, "The minimum energy of bending as a possible explanation of the biconcave shape of the human red blood cell", *Journal of Theoretical Biology* 26 (1970), 61–81, [doi:10.1016/S0022-5193(70)80032-7](https://doi.org/10.1016/S0022-5193(70)80032-7).
- U. Seifert, "Configurations of fluid membranes and vesicles", *Advances in Physics* 46 (1997), 13–137, Section 2.1, [doi:10.1080/00018739700101488](https://doi.org/10.1080/00018739700101488).
