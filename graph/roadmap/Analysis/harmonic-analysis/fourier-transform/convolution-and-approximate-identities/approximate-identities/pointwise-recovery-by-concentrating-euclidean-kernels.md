# Pointwise recovery by concentrating Euclidean kernels

For each $\varepsilon>0$, let $K_\varepsilon:\mathbb R^n\to\mathbb C$ be Lebesgue integrable, where $n\ge1$. Suppose that

$$
 \int_{\mathbb R^n} K_\varepsilon(y)\,dy=1,\qquad
 M=\sup_{\varepsilon>0}\int_{\mathbb R^n}|K_\varepsilon(y)|\,dy<\infty,
$$

and that for every $\delta>0$ the absolute mass $\int_{|y|>\delta}|K_\varepsilon(y)|\,dy$ tends to zero as $\varepsilon\downarrow0$. The kernels need not be nonnegative or supported on shrinking balls.

Let $f:\mathbb R^n\to\mathbb C$ be bounded and Lebesgue integrable. At each point $x$ where $f$ is continuous,

$$
 (K_\varepsilon*f)(x)=\int_{\mathbb R^n}K_\varepsilon(y)f(x-y)\,dy
 \ \longrightarrow\ f(x)\qquad (\varepsilon\downarrow0).
$$

If $f$ is continuous and vanishes outside a compact set, the convergence is uniform on the whole space:

$$
 \lim_{\varepsilon\downarrow0}\sup_{x\in\mathbb R^n}|(K_\varepsilon*f)(x)-f(x)|=0.
$$

## Depends on

- [Real $n$-space with the Euclidean norm](../../../../function-spaces/radial-sobolev-embedding/rn.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Open ball in a pseudometric space](../../../../../Topology/metric-spaces/metric-open-ball.md)
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)
- [Compact subset](../../../../../Topology/compactness/compact-subsets/compact-subset.md)

## Proof depends on

- [Norm of an integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md): unit mass lets one replace $f(x-y)$ in the error integral by $f(x-y)-f(x)$. Inside $B(0,\delta)$ the error is at most $M$ times the local oscillation $\sup_{|y|<\delta}|f(x-y)-f(x)|$. Outside, it is at most $2\sup|f|$ times the absolute tail; the sphere at radius $\delta$ is Lebesgue null. Choose $\delta$ using continuity, then $\varepsilon$ using concentration. For continuous compactly supported data, uniform continuity gives a single $\delta$ for all $x$.

## Related topics

- [Approximate identities in L¹(ℝ)](tendsto-e-lp-norm-convolution-rescale-su.md): norm convergence for a family of dilates on the real line is a different conclusion.

## Sources

- Juha Kinnunen, *Partial Differential Equations*, Aalto University, 2025, [§3.8, Definition 3.19 and Theorem 3.20, p. 81](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=84); [proof of the pointwise and uniform conclusions, p. 82](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=85).
