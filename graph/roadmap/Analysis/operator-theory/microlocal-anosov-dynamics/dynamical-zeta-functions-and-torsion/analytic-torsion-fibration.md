# Analytic torsion of a fibration with acyclic total and base cohomology

Let $\pi:M\to Z$ be a smooth fibration of closed manifolds with closed fibre $Y$. Give $M$, $Z$ and the vertical tangent bundle Riemannian metrics. Let $F$ be a flat complex vector bundle of finite rank on $M$ with a Hermitian metric, and write $Y_z=\pi^{-1}(z)$. Give the flat bundles $\mathcal H^q$ on $Z$ with fibres $H^q(Y_z;F|_{Y_z})$ the metrics of harmonic representatives. All cohomology here is twisted by the indicated flat bundle.

Use Shen's convention for the analytic torsion of a flat bundle $E$ on a closed manifold $W$:

$$
T_E(W)=\prod_{j=1}^{\dim W}(\det{}'\Delta_{j,E})^{(-1)^j j/2},
$$

where $\Delta_{j,E}$ is the Hodge Laplacian on $E$-valued $j$-forms and the prime denotes the zeta-regularized determinant omitting the zero modes.

Assume $H^*(M;F)=0$ and $H^*(Z;\mathcal H^q)=0$ for each $q$. If $\dim M$ is odd or the chosen Hermitian metric on $F$ induces a parallel metric on $\det F$, then

$$
T_F(M)=\exp\!\left(\int_Z e(TZ)\,\log T_{F|_{Y_z}}(Y_z)\right)
\prod_{q=0}^{\dim Y}T_{\mathcal H^q}(Z)^{(-1)^q}.
$$

Here $e(TZ)$ is the Euler form of the Levi-Civita connection, with values in the orientation line. If $\dim Z$ is odd the exponential factor is one.

## Depends on

- [Cohomology with local coefficients](../../../../Topology/algebraic-topology/homology-cohomology/cohomology-with-local-coefficients.md)
- [De Rham complex before introducing flat coefficients](../../../../Geometry/differential-geometry/differentiable-manifolds/differential-forms-and-integration/compactly-supported-forms-and-duality/de-rham-cohomology/de-rham-complex-and-cohomology.md)
- [Ray–Singer torsion](ray-singer-analytic-torsion.md) for the determinant construction in the unitary case, with reciprocal convention here.
- [Euler form in the oriented even-dimensional case](../../../../Geometry/differential-geometry/differentiable-manifolds/vector-bundles/local-coordinates-of-smooth-bundle-sections/chern-weil-and-characteristic-classes/gauss-bonnet-chern-theorem.md)

## Expansion

Separate the fibrewise flat cohomology and its metrics, zeta determinants for nonunitary flat coefficients, the Euler form with orientation coefficients and the torsion comparison for a fibration. Keep the two acyclicity hypotheses distinct.

## Sources

- S. Shen, [*Analytic Torsion and Dynamical Flow: A Survey on the Fried Conjecture*](https://webusers.imj-prg.fr/~shu.shen/publication/SurveyFried.pdf), Progress in Mathematics 338 (2021), §§1.1–1.2, Definitions 1.3–1.4 and Theorem 1.6, pp. 252–253; §1.3, Theorem 1.9, (1.15)–(1.16), pp. 254–255.
