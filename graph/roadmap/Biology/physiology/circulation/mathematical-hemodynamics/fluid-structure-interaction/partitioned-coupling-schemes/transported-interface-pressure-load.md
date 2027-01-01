# Pressure load on a transported test trace

Use the pressure space $V$, pressure trace $\gamma$ and interface displacement space $D$ of the
[discrete pressure increment](discrete-pressure-increment-operator.md). The fixed bijection
$A:\hat\Sigma\to\Sigma$ takes the reference interface to the moved interface. On $\Sigma$ let
$n$ be the outward fluid unit normal and $d\sigma$ the surface measure.

Let $X$ be a finite-dimensional real space of structure displacements on the reference structure,
with linear evaluation of their $\mathbb R^3$-valued fields on $\hat\Sigma$. Require the restriction of each
field to belong to $D$. The discrete structure trace $T:X\to D$ is that restriction in the fixed
interface coordinates. The transported trace of a test $\hat\varphi\in X$ at $x\in\Sigma$ is

$$
(UT\hat\varphi)(x)=(T\hat\varphi)(A^{-1}(x)),
$$

where $U$ is the same transport as for trial displacements. With $X^*$ the real linear dual,
the **pressure load** $L:V\to X^*$ is given by

$$
(Lp)(\hat\varphi)=\int_\Sigma (\gamma p)(x)\,n(x)\cdot(UT\hat\varphi)(x)\,d\sigma(x).
$$

Require the integrand to be integrable for every $p\in V$ and $\hat\varphi\in X$.
The input is a pressure representative, not a class modulo constants. The integral uses the
moved surface, with no change of integration variable to $\hat\Sigma$.

## Depends on

- [Discrete pressure increment with a fixed gauge](discrete-pressure-increment-operator.md)
- [Finite-dimensional vector space](../../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Linear map](../../../../../../Algebra/modules/linear-map.md)
- [Linear functionals valued in the scalars](../../../../../../LinearAlgebra/linear-maps-and-duality/dual-spaces-and-linear-functionals/the-algebraic-dual-of-a-module/linear-functionals-valued-in-the-scalars.md)
- [Surface measure on the boundary](../../../../../biophysics/weak-cahn-hilliard-darcy-tumour-models/surface-measure.md)
- [Euclidean inner product](../../../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/complex-inner-product-and-its-induced-norm.md)
- [Integrability](../../../../../../MeasureTheory/integration/bochner-integration-and-integrability/bochner-integrability/an-integrable-function.md)
- [Bochner integral](../../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

None; this defines the load by its action on structure tests.

## Sources

- The restriction to the reference interface and the transport of its discrete fields are conventions defined here.
- J.-F. Gerbeau and M. Vidrascu, *A quasi-Newton algorithm based on a reduced model for fluid-structure interaction problems in blood flows*,
  ESAIM: M2AN **37** (2003), §2.2, pp. 633–634, (7)–(8), and §4.4, pp. 639–640, steps 3.1(i)–(iv) (not read; unverified), for the load in the tangent action.
