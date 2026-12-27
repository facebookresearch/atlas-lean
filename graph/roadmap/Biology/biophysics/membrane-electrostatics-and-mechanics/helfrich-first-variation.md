# First variation of the Helfrich free energy

Let $S$ be a smooth closed vesicle surface with outward unit normal $N$, area element $dA$ and curvatures $H=\tfrac12\operatorname{tr}(-dN)$ and $K=\det(-dN)$. Fix the parameters of the Helfrich free energy $F$: bending modulus $k_c>0$, spontaneous curvature $c_0$, tension $\lambda$ and pressure difference $p$ (outside minus inside).

For a smooth displacement field $W:S\to\mathbb R^3$ let $u(x)=\langle W(x),N(x)\rangle$ be its normal component and $S_t=\{x+tW(x): x\in S\}$ for small $|t|$. The first variation is

$$
\left.\frac{d}{dt}\right|_{t=0}F(S_t)=\int_S u\left[p-2\lambda H+k_c(2H+c_0)(2H^2-c_0H-2K)+2k_c\Delta_S H\right]dA,
$$

where $\Delta_S=\operatorname{div}_S\operatorname{grad}_S$. No equilibrium condition is imposed on $S$.

## Depends on

- [Helfrich free energy of a closed vesicle](helfrich-free-energy.md)
- [Normal variations of a closed vesicle](vesicle-normal-variations.md)
- [Shape-equation expression](helfrich-sphere-stability/shape-lhs.md)
- [Laplace–Beltrami operator](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian.md)

## Proof depends on

- [Normal variation of mean curvature](normal-variation-mean-curvature.md)
- [Variation of the area density](../../../Geometry/differential-geometry/curves-and-surfaces/surfaces-and-hypersurfaces/curvature-of-hypersurfaces/minimal-surfaces/area-variation.md)
- [Reynolds transport theorem for the enclosed volume](../../../Physics/fluid-mechanics/reynolds-transport-theorem/reynolds-transport-theorem-flux-form.md)
- [Smooth extension with prescribed support](../../../Geometry/differential-geometry/differentiable-manifolds/smooth-bump-functions-and-partitions-of-unity/exists-cont-mdiff-eq-on-tsupport-subset.md)
- [Product rule for a real parameter](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md)
- [Differentiation under the integral sign](../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md)
- [Riemannian integration by parts and the scalar Laplacian](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/bochner-and-hodge-theory/riemannian-hodge-star-and-codifferential.md)
- [Stokes’ theorem](../../../Geometry/differential-geometry/differentiable-manifolds/differential-forms-and-integration/stokes-theorem-on-manifolds-with-boundary/stokes-for-a-smooth-manifold-with-boundary.md)

## Sources

- R. Capovilla and J. Guven, [*Second variation of the Helfrich-Canham Hamiltonian and reparametrization invariance*](https://arxiv.org/abs/cond-mat/0405655v1), J. Phys. A: Math. Gen. 37 (2004), 5983, §6, manuscript pp. 12–14, Eqs. (68), (70), (72)–(73), (79)–(82), for a closed surface and $u=\mathbf W\cdot N$. In their notation (§§2–3, pp. 3–5, Eqs. (3), (7)–(8), (14), (17)–(20)), the curvature trace is $-2H$, the scalar curvature is $2K$, and the parameters here correspond to $\alpha=k_c/2$, $\mu=\lambda+k_c c_0^2/2$, $\beta=-k_c c_0$, $P=-p$.
- Z. C. Tu and Z. C. Ou-Yang, [*Elastic theory of low-dimensional continua and its applications in bio- and nano-structures*](https://arxiv.org/abs/0706.0001v2), J. Comput. Theor. Nanosci. 5 (2008), §III.B, p. 430, Eqs. (76)–(77) for the energy density and shape-equation conventions; Appendix B, p. 443, Eqs. (B8)–(B9).
