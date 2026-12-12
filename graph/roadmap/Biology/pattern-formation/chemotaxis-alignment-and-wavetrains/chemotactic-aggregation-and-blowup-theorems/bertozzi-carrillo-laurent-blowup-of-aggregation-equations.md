# Bertozzi-Carrillo-Laurent theorem on finite-time blow-up in multidimensional aggregation equations with mildly singular kernels

Inviscid aggregation equations with radial attractive kernels concentrate mass at a point in finite time exactly when the kernel satisfies the Osgood-type condition $\int_0^1 dr/k'(r) < \infty$, e.g. for kernels behaving like $\lvert x\rvert$ near the origin.

Let $d \ge 1$ and consider $\rho_t + \nabla\cdot(\rho v) = 0$, $v = -\nabla K * \rho$ on $\mathbb{R}^d$, where $K(x) = k(\lvert x\rvert)$, $k \in C^1(0, \infty) \cap C^0([0, \infty))$ is nondecreasing with $k'(r) > 0$ for small $r > 0$, and $\nabla K$ is Lipschitz away from the origin with the monotonicity conditions of the source. Let $\rho_0 \ge 0$ be bounded with compact support and positive mass.

**Theorem (Bertozzi–Carrillo–Laurent 2009).** Under the hypotheses above: if $\int_0^1 dr/k'(r) < \infty$ the solution concentrates mass at a point in finite time, so $\lVert\rho(t)\rVert_{L^\infty} \to \infty$ as $t \to T^* < \infty$; if instead

$$
\int_0^1 \frac{dr}{k'(r)} = \infty ,
$$

then the solution stays in $L^\infty$ for all finite times and any collapse can only happen as $t \to \infty$. The proof follows Lagrangian characteristics and compares the support radius with an ODE governed by $k'$.

## Depends on

None.

## Proof depends on

- [Picard–Lindelöf theorem with an explicit existence interval](../../../../Analysis/ordinary-differential-equations/picard-iteration/picard-lindelof-theorem.md)
- [Gronwall inequality in integral form](../../../../Analysis/ordinary-differential-equations/gronwall-inequality/gronwall-inequality-integral-form.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Lagrangian characteristics and well-posedness in L-infinity
2. Comparison ODE for the support radius and the Osgood condition
3. Finite-time versus infinite-time collapse dichotomy

## Sources

- [A. L. Bertozzi, J. A. Carrillo and T. Laurent, *Blow-up in multidimensional aggregation equations with mildly singular interaction kernels*, Nonlinearity 22 (2009), 683-710](https://doi.org/10.1088/0951-7715/22/3/009)
