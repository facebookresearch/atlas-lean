# Discrete pressure increment with a fixed gauge

Fix the moved fluid region $\Omega\subseteq\mathbb R^3$ of the [reduced pressure model](reduced-pressure-model.md),
with outward unit normal $n$, interface $\Sigma$ and remaining boundary $\Gamma_F$.
Write $d\sigma$ for surface measure. Fix a fluid density $\rho_F>0$ and a time step $\delta t>0$.
Let $D$ be a finite-dimensional real space of $\mathbb R^3$-valued fields on the reference interface $\hat\Sigma$.
For a fixed bijection $A:\hat\Sigma\to\Sigma$, put $Uz=z\circ A^{-1}$ for $z\in D$.

Use the same finite-dimensional real space $V\subseteq H^1(\Omega)$ for pressure increments and tests.
Fix a linear boundary trace $\gamma$ on $V$ with $\gamma q=0$ almost everywhere on $\Gamma_F$
for each $q\in V$. This is homogeneous increment data, not the traction of the full fluid problem.
Require the displayed integrands to be integrable for all $p,q\in V$ and $z\in D$.
With $V^*$ the real linear dual, use the maps $B:V\to V^*$ and $G:D\to V^*$ given by

$$
(Bp)(q)=\int_\Omega \nabla p\cdot\nabla q\,dx,\qquad
(Gz)(q)=-\frac{\rho_F}{(\delta t)^2}\int_\Sigma (Uz\cdot n)\,\gamma q\,d\sigma.
$$

Here the gradients are weak gradients. A right-hand side is compatible if it belongs to the range
of $B$. Require $G(D)\subseteq B(V)$. Fix a linear selection $J:G(D)\to V$ satisfying
$B(J\ell)=\ell$ for every $\ell\in G(D)$. This selection fixes the gauge: it chooses one
representative from the solutions differing by elements of $\ker B$. The **discrete pressure
increment operator** is

$$
P:D\to V,\qquad Pz=J(Gz).
$$

The equation is tested against all of $V$ even when a gauge is needed. Compatibility and the
selection are part of the data, including when $\Gamma_F$ is empty.

## Depends on

- [Fixed-domain pressure model for fluid–structure coupling](reduced-pressure-model.md)
- [Bijective function](../../../../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/bijective-function.md)
- [Finite-dimensional vector space](../../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Linear map](../../../../../../Algebra/modules/linear-map.md)
- [Linear functionals valued in the scalars](../../../../../../LinearAlgebra/linear-maps-and-duality/dual-spaces-and-linear-functionals/the-algebraic-dual-of-a-module/linear-functionals-valued-in-the-scalars.md)
- [Range of a linear map](../../../../../../Algebra/modules/range-linear-map.md)
- [Kernel of a linear map](../../../../../../Algebra/modules/kernel-linear-map.md)
- [An $H^1$ function with its weak gradient](../../../../../biophysics/weak-cahn-hilliard-darcy-tumour-models/has-l2-grad-on.md)
- [Trace on the boundary](../../../../../biophysics/weak-cahn-hilliard-darcy-tumour-models/is-trace-on.md)
- [Surface measure on the boundary](../../../../../biophysics/weak-cahn-hilliard-darcy-tumour-models/surface-measure.md)
- [Euclidean inner product](../../../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/complex-inner-product-and-its-induced-norm.md)
- [Integrability](../../../../../../MeasureTheory/integration/bochner-integration-and-integrability/bochner-integrability/an-integrable-function.md)
- [Bochner integral](../../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

None; this defines a discrete solve on compatible data.

## Sources

- The variational spaces and the gauge are conventions defined here for the pressure increment.
- J.-F. Gerbeau and M. Vidrascu, *A quasi-Newton algorithm based on a reduced model for fluid-structure interaction problems in blood flows*,
  ESAIM: M2AN **37** (2003), §3.1, p. 635, (15), and §4.4, pp. 639–640, steps 3.1(i)–(iv) (not read; unverified), for the pressure problem and its increment.
