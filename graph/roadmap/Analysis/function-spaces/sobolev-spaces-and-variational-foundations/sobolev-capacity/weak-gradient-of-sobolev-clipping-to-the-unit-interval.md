# Weak gradient of Sobolev clipping to the unit interval

**Lemma (Kinnunen, §2.2, Theorem 2.3 and Remarks 2.4(4)).** Let $n\ge 1$ be an integer, let $1<p<\infty$, and let $u\in W^{1,p}(\mathbb R^n)$ be real-valued. Define $v=\max\{0,\min\{u,1\}\}$. Then $v\in W^{1,p}(\mathbb R^n)$, $0\le v\le 1$ almost everywhere, and its weak gradient satisfies

$$
\nabla v=\begin{cases}
\nabla u,&0<u<1,\\
0,&u\le 0\text{ or }u\ge 1
\end{cases}
$$

almost everywhere. In particular, $|v|\le |u|$ and $|\nabla v|\le |\nabla u|$ almost everywhere, where the magnitude of a gradient is its Euclidean norm.

## Depends on

- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../sobolev-embedding-theorem/mem-sobolev-wk.md): at order one, the function and its weak first partial derivatives have integrable $p$th powers on the whole space.
- [Weak partial derivative on an open set](../../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/is-weak-partial-deriv-on.md): the weak gradient consists of the first weak partial derivatives.
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md): the range bounds and gradient identities are understood up to Lebesgue null sets.

## Proof depends on

- [Weak gradients of the positive and negative parts](../composition-and-truncation/weak-gradients-of-the-positive-and-negative-parts.md): the positive part is globally Sobolev, and its weak gradient vanishes where the original function is nonpositive.
- [Strong approximation by symmetric truncations](../composition-and-truncation/strong-approximation-by-symmetric-truncations.md): use the local rule for a one-sided cutoff at a constant, not the symmetric convergence assertion.
- [Test function on an open set](../../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md): every test on the whole space has compact support in some bounded ball, so the local weak derivative identities suffice.
- [Monotonicity of the integral almost everywhere](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-mono-ae.md): the bounds by the original function and gradient give global integrability of the clipped function’s and gradient’s $p$th powers.

## Proof

Set $u_+=\max\{u,0\}$, so $v=\min\{u_+,1\}$. The positive-part rule gives $u_+\in W^{1,p}(\mathbb R^n)$, with weak gradient $\nabla u$ where $u>0$ and zero where $u\le 0$, almost everywhere. The one-sided cutoff rule gives Sobolev membership for $v$ on each ball about the origin of positive integer radius. On each ball its weak gradient equals $\nabla u_+$ where $u_+<1$ and vanishes where $u_+\ge 1$, almost everywhere. Combining the two rules yields the displayed formula, including at both cutoff levels. The balls form a countable cover, so the formula holds almost everywhere on the whole space.

The inequalities $0\le v\le u_+\le |u|$ give the bound on $|v|$, and the gradient formula gives the bound on $|\nabla v|$. The $p$th powers of both bounds are integrable on $\mathbb R^n$. Every smooth compactly supported test is supported inside one of the balls, so the displayed gradient is also the global weak gradient. Thus $v\in W^{1,p}(\mathbb R^n)$.

## Sources

- Juha Kinnunen, [*Sobolev Spaces*, §2.2, “Truncation”](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=32), Department of Mathematics, Aalto University, 2026, Theorem 2.3 and its proof, printed pp. 29–30, and Remarks 2.4(4), printed p. 31.
