# Helfrich free energy of a closed vesicle

Let the vesicle be a bounded region $U$ in $\mathbb R^3$ with smooth, closed, embedded boundary $S$. Use the outward unit normal $N$ and the induced metric. The shape operator is $-dN$; its half-trace is the mean curvature $H$ and its determinant is the Gaussian curvature $K$. The sphere convention is $H=-1/R$ and $K=1/R^2$ for radius $R>0$.

Fix a bending modulus $k_c>0$ and real constants $c_0$ (spontaneous curvature), $\lambda$ (surface tension) and $p=p_{\rm out}-p_{\rm in}$ (exterior minus interior pressure). With the Gaussian bending modulus $\bar k$ set to zero, the free energy is

$$
F(S)=\int_S \left[\frac{k_c}{2}(2H+c_0)^2+\lambda\right]dA+pV.
$$

Here $dA$ is surface area, $A=\int_S dA$ is the total area and $V$ is the Euclidean volume of $U$.

## Depends on

- [First fundamental form and induced area element](../../../Geometry/differential-geometry/curves-and-surfaces/surfaces-and-hypersurfaces/smooth-embedded-surface-patches/fundamental-forms-and-gauss-bonnet/first-fundamental-form-of-a-surface.md)
- [Shape operator and signed mean curvature](../../../Geometry/differential-geometry/curves-and-surfaces/surfaces-and-hypersurfaces/smooth-embedded-surface-patches/fundamental-forms-and-gauss-bonnet/second-fundamental-form-and-gauss-map.md)
- [Surface integration across charts](../../../Geometry/differential-geometry/curves-and-surfaces/surfaces-and-hypersurfaces/smooth-embedded-surface-patches/unsigned-area.md)
- [Integral of a real function](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Euclidean volume](../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)

## Sources

- Z. C. Tu, [*Geometry of membranes*](https://arxiv.org/abs/1106.2370v2), J. Geom. Symmetry Phys. 24 (2011), §2.2, p. 50, Eq. (12) and the sign of $k_c$; §3.1, p. 52, Eq. (19) with $\bar k=0$.
- Z. C. Tu and Z. C. Ou-Yang, [*Elastic theory of low-dimensional continua and its applications in bio- and nano-structures*](https://arxiv.org/abs/0706.0001v2), J. Comput. Theor. Nanosci. 5 (2008), pp. 423–424, Eqs. (2)–(6); §II.C.1, p. 427, Eq. (56); §III.B, p. 430, Eq. (76) with $\bar k=0$ and the pressure and sphere conventions around Eqs. (77)–(78).
