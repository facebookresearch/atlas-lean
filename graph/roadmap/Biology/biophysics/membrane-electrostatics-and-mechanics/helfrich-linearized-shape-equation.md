# Second variation from the linearized vesicle shape equation

Let $S$ be a smooth closed vesicle surface with outward unit normal $N$. For the Helfrich free energy $F$ fix bending modulus $k_c>0$ and real constants $c_0$ (spontaneous curvature), $\lambda$ (tension) and $p$ (outside minus inside pressure). On any such surface $M$ write

$$
E_M=p-2\lambda H+k_c(2H+c_0)(2H^2-c_0H-2K)+2k_c\Delta_M H
$$

for the shape-equation expression. Here $H$ and $K$ are the half-trace and determinant of the negative differential of the outward unit normal of $M$, and $\Delta_M=\operatorname{div}_M\operatorname{grad}_M$.

Assume $E_S=0$ everywhere on $S$. For each smooth real speed $u$ on $S$ put $X_t(x)=x+t u(x)N(x)$ and $S_t=X_t(S)$ for small $|t|$. The second variation is

$$
\left.\frac{d^2}{dt^2}\right|_{t=0} F(S_t)
=\int_S u(x)\left.\frac{d}{dt}\right|_{t=0} E_{S_t}(X_t(x))\,dA(x),
$$

where $dA$ is the area element on the original surface.

## Depends on

- [Helfrich free energy of a closed vesicle](helfrich-free-energy.md)
- [Normal variations of a closed vesicle](vesicle-normal-variations.md)
- [Shape-equation expression](helfrich-sphere-stability/shape-lhs.md)
- [Laplace–Beltrami operator](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian.md)

## Proof depends on

- [First variation of the Helfrich free energy](helfrich-first-variation.md)
- [Variation of the area density](../../../Geometry/differential-geometry/curves-and-surfaces/surfaces-and-hypersurfaces/curvature-of-hypersurfaces/minimal-surfaces/area-variation.md)
- [Product rule for a real parameter](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md)
- [Differentiation under the integral sign](../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md)
- [Stokes’ theorem](../../../Geometry/differential-geometry/differentiable-manifolds/differential-forms-and-integration/stokes-theorem-on-manifolds-with-boundary/stokes-for-a-smooth-manifold-with-boundary.md)

## Sources

- R. Capovilla and J. Guven, [*Second variation of the Helfrich-Canham Hamiltonian and reparametrization invariance*](https://arxiv.org/abs/cond-mat/0405655v1), J. Phys. A: Math. Gen. 37 (2004), 5983, §6, manuscript p. 14, Eqs. (81)–(83) and §8, pp. 17–18, Eqs. (107)–(111). Their $F_{(2)}$ denotes the quadratic Taylor term $t^2\delta^2 F[u]/2$, with $t$ their $\epsilon$; the curvature and parameter conventions are those in the [first variation](helfrich-first-variation.md).
