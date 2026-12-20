# Integral second variation on a spherical vesicle

Let $S$ be a sphere of radius $R>0$, with outward unit normal $N$, mean curvature $H=-1/R$ and Gaussian curvature $K=1/R^2$. Take the Helfrich free energy $F$ with bending modulus $k_c>0$ and fixed real spontaneous curvature $c_0$, tension $\lambda$ and pressure difference $p$ (outside minus inside). Assume the sphere condition

$$
pR^2+2\lambda R-k_c c_0(2-c_0R)=0.
$$

For a smooth real normal speed $u$ on $S$, let $\delta^2 F[u]$ be the second derivative at zero along $x\mapsto x+t u(x)N(x)$. Write $\nabla$ for the surface gradient, $\operatorname{div}_S$ for the tangential trace of a field's differential, $\Delta=\operatorname{div}_S\nabla$ for the surface Laplacian and $dA$ for surface area. Use the second-class gradient $\widetilde\nabla u=(-dN)(\nabla u)$, with shape operator $-dN=-I/R$ and $I$ the identity on each tangent plane. The dot denotes the induced inner product. Then

$$
\begin{aligned}
\delta^2 F[u]={}& k_c\int_S\big[(\Delta u)^2+(2H+c_0)\nabla(2Hu)\cdot\nabla u\big]dA\\
&+\int_S\big[4k_c(2H^2-K)^2+k_c K(c_0^2-4H^2)+2\lambda K-2Hp\big]u^2\,dA\\
&+\int_S\big[k_c(14H^2+2c_0 H-4K-c_0^2/2)-\lambda\big]u\Delta u\,dA\\
&-2k_c\int_S(2H+c_0)\big[\nabla u\cdot\widetilde\nabla u+2u\operatorname{div}_S(\widetilde\nabla u)\big]dA.
\end{aligned}
$$

## Depends on

- [Helfrich free energy of a closed vesicle](helfrich-free-energy.md)
- [Normal variations of a closed vesicle](vesicle-normal-variations.md)
- [Sphere condition](helfrich-sphere-stability/shape-lhs-sphere-eq-zero-iff.md)
- [Surface divergence](../../pattern-formation/turing-patterns-and-diffusion-driven-instability/surface-divergence.md)
- [Shape operator](../../../Geometry/differential-geometry/curves-and-surfaces/surfaces-and-hypersurfaces/smooth-embedded-surface-patches/fundamental-forms-and-gauss-bonnet/second-fundamental-form-and-gauss-map.md)
- [Riemannian gradient](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/riemannian-gradient-and-hessian/riemannian-gradient.md)
- [Laplace–Beltrami operator](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian.md)

## Proof depends on

- [Second variation from the linearized vesicle shape equation](helfrich-linearized-shape-equation.md)
- [Normal variation of mean curvature](normal-variation-mean-curvature.md)
- [Rotation of a vesicle frame under normal displacement](vesicle-frame-rotation.md)
- [Covariant Hessian](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/riemannian-gradient-and-hessian/hessian.md)
- [Symmetry of mixed partial derivatives](../../../Analysis/real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/iterated-partial-deriv-commute.md)
- [Riemannian integration by parts](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/bochner-and-hodge-theory/riemannian-hodge-star-and-codifferential.md)

## Sources

- Z. C. Tu and Z. C. Ou-Yang, [*Elastic theory of low-dimensional continua and its applications in bio- and nano-structures*](https://arxiv.org/abs/0706.0001v2), J. Comput. Theor. Nanosci. 5 (2008), §III.B.1, p. 430, Eq. (78); §III.B.2, p. 431, Eq. (82) restricted to the sphere considered immediately below it, with $u=\Omega_3$. For the operator convention see p. 424, Eqs. (5)–(6), and Appendix C, p. 444, the definitions following Eq. (C4) and Eqs. (C12)–(C16).
