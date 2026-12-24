# Spherical harmonics diagonalize the Helfrich second variation

Let $S$ be a sphere of radius $R>0$ centered at the origin. Fix bending modulus $k_c>0$, spontaneous curvature $c_0$, tension $\lambda$ and pressure difference $p$ (outside minus inside) in the Helfrich free energy $F$. Suppose

$$
pR^2+2\lambda R-k_c c_0(2-c_0R)=0.
$$

Let $L\ge 0$ be an integer. For $0\le l<L$ and $-l\le m\le l$, let $Y_{lm}$ be smooth complex spherical harmonics on $S$. Use the following eigenvalue and normalization conventions, with $\Delta_S$ acting on real and imaginary parts and $dA$ denoting surface area:

$$
\Delta_S Y_{lm}=-\frac{l(l+1)}{R^2}Y_{lm},\qquad
\int_S \overline{Y_{lm}}Y_{jn}\,\frac{dA}{R^2}
=\begin{cases}1 & (l,m)=(j,n),\\0 & (l,m)\ne(j,n).\end{cases}
$$

Choose complex coefficients $a_{lm}$ such that the normal speed

$$
u=\sum_{l=0}^{L-1}\sum_{m=-l}^{l} a_{lm}Y_{lm}
$$

is real. The second derivative of $F$ at $t=0$ for the displacement $x\mapsto x+t u(x)x/R$ is the finite quadratic form

$$
\delta^2F[u]=\sum_{l=0}^{L-1}\sum_{m=-l}^{l}|a_{lm}|^2 q_l(p),
\qquad q_l(p)=\frac{R}{2}\big[l(l+1)-2\big]
\left(\frac{2k_c[l(l+1)-c_0R]}{R^3}-p\right).
$$

Both sums over degrees are empty when $L=0$. For $L>0$ the degree-zero coefficient is included, with no restriction that $a_{00}$ vanish.

## Depends on

- [Helfrich free energy of a closed vesicle](helfrich-free-energy.md)
- [Normal variations of a closed vesicle](vesicle-normal-variations.md)
- [Sphere condition](helfrich-sphere-stability/shape-lhs-sphere-eq-zero-iff.md)
- [Laplace–Beltrami operator](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian.md)
- [Mode coefficient](helfrich-sphere-stability/mode-coeff.md)
- [Finite quadratic form](helfrich-sphere-stability/second-variation.md) (index $m+l$ for order $m$)

## Proof depends on

- [Integral second variation on a spherical vesicle](helfrich-sphere-integral-variation.md)
- [Additivity of the integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md)
- [Homogeneity of the integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-smul.md)
- [Riemannian integration by parts](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/bochner-and-hodge-theory/riemannian-hodge-star-and-codifferential.md)

## Sources

- Z. C. Tu and Z. C. Ou-Yang, [*Elastic theory of low-dimensional continua and its applications in bio- and nano-structures*](https://arxiv.org/abs/0706.0001v2), J. Comput. Theor. Nanosci. 5 (2008), §III.B.1, p. 430, Eq. (78); §III.B.2, p. 431, Eq. (82) and the unnumbered spherical harmonic expansion and mode sum immediately before Eq. (83), here for finite expansions.
