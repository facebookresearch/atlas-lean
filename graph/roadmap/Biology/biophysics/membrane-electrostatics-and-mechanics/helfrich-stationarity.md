# Stationarity and the Ou-Yang–Helfrich shape equation

Let $S$ be a smooth closed vesicle surface with outward unit normal $N$, mean curvature $H$ and Gaussian curvature $K$ computed from $-dN$. Let $F$ be the Helfrich free energy with bending modulus $k_c>0$, spontaneous curvature $c_0$, surface tension $\lambda$ and pressure difference $p$ (outside minus inside). Hold these parameters fixed.

Suppose the first variation vanishes for every smooth real normal speed $u$ on $S$:

$$
\left.\frac{d}{dt}\right|_{t=0} F\bigl(\{x+t u(x)N(x):x\in S\}\bigr)=0.
$$

Then at each point of $S$ the shape equation is

$$
p-2\lambda H+k_c(2H+c_0)(2H^2-c_0 H-2K)+2k_c\Delta_S H=0,
$$

where $\Delta_S=\operatorname{div}_S\operatorname{grad}_S$ is the Laplace–Beltrami operator of the induced metric. The stationarity hypothesis tests the full functional, including $\lambda A+pV$, not just the bending term on variations preserving area $A$ and volume $V$.

## Depends on

- [Helfrich free energy of a closed vesicle](helfrich-free-energy.md)
- [Normal variations of a closed vesicle](vesicle-normal-variations.md)
- [Shape-equation expression](helfrich-sphere-stability/shape-lhs.md)
- [Laplace–Beltrami operator](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian.md)

## Proof depends on

- [First variation of the Helfrich free energy](helfrich-first-variation.md)
- [Smooth extension with prescribed support](../../../Geometry/differential-geometry/differentiable-manifolds/smooth-bump-functions-and-partitions-of-unity/exists-cont-mdiff-eq-on-tsupport-subset.md)
- [Surface area in regular coordinates](../../../Geometry/differential-geometry/curves-and-surfaces/surfaces-and-hypersurfaces/smooth-embedded-surface-patches/unsigned-area.md)

## Sources

- Z. C. Tu and Z. C. Ou-Yang, [*Elastic theory of low-dimensional continua and its applications in bio- and nano-structures*](https://arxiv.org/abs/0706.0001v2), J. Comput. Theor. Nanosci. 5 (2008), §II.C.1, pp. 427–428, Eqs. (56)–(57); §III.B.1, p. 430, Eq. (77); Appendix B, p. 443, Eqs. (B8)–(B10) and the closing paragraph; Appendix C, p. 444, Eqs. (C2) and (C14).
- Z. C. Tu, [*Geometry of membranes*](https://arxiv.org/abs/1106.2370v2), J. Geom. Symmetry Phys. 24 (2011), §3.1, p. 52, Eqs. (19)–(20) and the interpretation of $\lambda$ and $p$ as multipliers.
