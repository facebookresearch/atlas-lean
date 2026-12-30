# Weak-gradient bound for a Sobolev cutoff

**Lemma (cutoff estimate in Kinnunen, Lemma 4.14).** Let $n$ be a positive integer, let $1<p<\infty$ with $p>n$, and fix $x\in\mathbb R^n$ and $0<r\le1$. Write $B(x,s)=\{y\in\mathbb R^n:|y-x|<s\}$ for the open Euclidean ball of radius $s>0$. Let $u\in W^{1,p}(\mathbb R^n)$ be real-valued, and let $\eta:\mathbb R^n\to\mathbb R$ be smooth with compact support in $B(x,2)$, $0\le\eta\le1$, $\eta=1$ on $B(x,r)$, and $|\nabla\eta|\le2$. Then $\eta u\in W^{1,p}(\mathbb R^n)$ and

$$
\int_{\mathbb R^n}|\nabla(\eta u)(y)|^p\,dy
\le 4^p\int_{B(x,2)}\bigl(|u(y)|^p+|\nabla u(y)|^p\bigr)\,dy.
$$

The gradients of the Sobolev functions are weak gradients. Vector lengths are Euclidean, and the integrals use Lebesgue measure. The factor $4^p$ does not depend on $r$.

## Depends on

- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md)
- [Weak derivative](../../../function-spaces/sobolev-embedding-theorem/is-weak-deriv.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)

## Proof depends on

- [Test function on an open set](../../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md): multiplication by $\eta$ preserves smoothness and compact support of the test function.
- [Monotonicity of the integral almost everywhere](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-mono-ae.md): integrate the pointwise gradient estimate on $B(x,2)$.

## Proof

For a coordinate index $j\in\{1,\ldots,n\}$, write $\partial_j$ for differentiation in that coordinate, interpreted weakly on $u$. If $\varphi$ is a smooth compactly supported test function on $\mathbb R^n$, then so is $\eta\varphi$. Expanding the classical derivative of $\eta\varphi$ and using the weak derivative identity for $u$ gives, with all integrals over $\mathbb R^n$,

$$
\int (\eta u)\,\partial_j\varphi
=\int u\,\partial_j(\eta\varphi)-\int u\varphi\,\partial_j\eta
=-\int (\eta\,\partial_j u+u\,\partial_j\eta)\varphi.
$$

The bounds on $\eta$ and $\nabla\eta$ make the product and the displayed weak derivatives $p$-integrable. Thus $\eta u$ lies in the stated Sobolev space and $\nabla(\eta u)=\eta\nabla u+u\nabla\eta$ almost everywhere. Both summands vanish outside $B(x,2)$. By the triangle inequality and the bounds on the cutoff, almost everywhere in the ball,

$$
|\nabla(\eta u)|^p
\le 2^p\bigl(|\eta\nabla u|^p+|u\nabla\eta|^p\bigr)
\le 4^p\bigl(|\nabla u|^p+|u|^p\bigr).
$$

Integrating proves the bound.

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), §4.2, [Lemma 4.14, cutoff choice on p. 100](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=103) and [cutoff gradient estimate on p. 101](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=104); §1.3, [Lemma 1.14(5), pp. 9–10](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=12), for the weak product rule and its first-order proof.
