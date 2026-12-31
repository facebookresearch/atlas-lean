# Pressure, energy and uniqueness for Sobolev-smooth Euler solutions

Let $\|\cdot\|$ be the norm of $L^2(\mathbb R^3;\mathbb R^3)$, and let $\mathbb P$ be the orthogonal projection of this space onto the closed subspace of the fields with weak divergence $0$. Let $(v,p)$ be an [all-orders Sobolev solution of the Euler equations](local-euler-sobolev-class.md) on an interval $I$, with the path $w$ of its definition. Then:

1. $w=-\mathbb P(D_xv\,v)$ and $\nabla_xp=-(D_xv\,v-\mathbb P(D_xv\,v))$ at all interior times $t$ of $I$. So $v$ determines $w$ and $\nabla_xp$ at these times, and it determines $p(\cdot,t)$ up to a constant that depends on $t$.
2. $\|v(\cdot,t)\|=\|v(\cdot,0)\|$ for all $t\in I$.
3. If $(v_1,p_1)$ and $(v_2,p_2)$ are two such solutions on $I$, then for all $t\in I$

$$
\|v_1(\cdot,t)-v_2(\cdot,t)\|\le\|v_1(\cdot,0)-v_2(\cdot,0)\|\,\exp\Bigl|\int_0^t\sup_x\|D_xv_2(x,s)\|\,ds\Bigr| .
$$

In particular the initial value determines $v$ on $I$, and at every interior time $t$ it determines $p(\cdot,t)$ up to a constant that depends on $t$.

## Depends on

- [All-orders Sobolev Euler solutions on a time interval](local-euler-sobolev-class.md)

## Proof depends on

- [Gradients with square integrable derivatives are orthogonal to divergence-free fields in $L^2(\mathbb R^3)$](gradients-are-orthogonal-to-divergence-free-fields.md), for $\nabla_xp$, $\nabla(|v|^2/2)=(D_xv)^{\mathsf T}v$ and $\nabla(|d|^2/2)$ orthogonal to divergence-free fields.
- [Paths of functions with square integrable derivatives of all orders](sobolev-smooth-path.md), assertions 1 and 2, for continuity of $\sup_x\|D_xv_2(x,t)\|$ and for products of Sobolev-smooth paths.
- [Strict derivative of the squared norm](../../hilbert-spaces/derivatives-of-the-norm/has-strict-fderiv-at-norm-sq.md), for $\frac d{dt}\|f(t)\|^2=2\langle f(t),f'(t)\rangle$ at interior times.
- [Derivative of an interval integral at the upper endpoint](../../real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md), for $A(t)=\int_0^ta(s)\,ds$ with continuous $a$.
- [Mean value theorem for real functions](../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md), for monotonicity and constancy from the sign of a derivative on the interior of $I$.
- [Continuous functions equal almost everywhere agree everywhere](../../../MeasureTheory/measures/regular-measures/supports-and-positivity-of-measures/equality-of-continuous-functions-almost-everywhere.md), for two continuous paths $w$ with the same $L^2$ class at a time.
- [Cauchy–Schwarz inequality in an inner product space](../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md), with the operator-norm bound $|d\cdot(D_xv_2\,d)|\le\|D_xv_2\|\,|d|^2$ (plain text; Mathlib, `ContinuousLinearMap.le_opNorm`).
- [Derivative of a product of functions with values in a normed algebra](../../calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md) and [The complex exponential is holomorphic and equal to its own derivative](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md), restricted to real arguments, with the chain rule for the composed exponential (plain text; Mathlib, `HasDerivAt.exp`), for the derivative of $y\,e^{\mp2A}$.
- A limit of elements of a closed subspace lies in it; if $f=h+h'$ with $h$ in a closed subspace and $h'$ orthogonal to it, then $h$ is the orthogonal projection of $f$ (plain text; Mathlib, `Submodule.eq_starProjection_of_mem_orthogonal'`); a smooth divergence-free field has weak divergence $0$, by integration by parts against compactly supported tests; a function on $\mathbb R^3$ with zero gradient is constant (plain text; Mathlib, `is_const_of_fderiv_eq_zero`); suprema satisfy $|\sup|f|-\sup|g||\le\sup|f-g|$ (plain text); and $A(t)=\int_0^ta$ for $a$ continuous on $I$ is defined on $I$ and continuous there, including at endpoints, $a$ being interval integrable on each closed segment between $0$ and $t\in I$ (plain text; Mathlib, `ContinuousOn.intervalIntegrable`, `intervalIntegral.continuousOn_primitive_interval'`).

## Expansion

- Settle the lemma page on orthogonality linked under `## Proof depends on`, then formalize the statement. The comparison with less regular solutions is left aside.

## Sources

- The statement and its proof are derived here.
