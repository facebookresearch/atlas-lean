# Bounded coordinate difference quotients give local weak derivatives

Let $n\ge 1$ be an integer, let $1<p<\infty$, and let $V$ be a nonempty open set with compact closure contained in an open set $\Omega\subseteq\mathbb R^n$. Let $u:\Omega\to\mathbb R$ be Lebesgue measurable, integrable on compact subsets of $\Omega$, and in $L^p(V)$ upon restriction. Set $\delta=\inf\{|x-y|:x\in V,\ y\in\mathbb R^n\setminus\Omega\}$, with $\inf\varnothing=+\infty$. For $0<|h|<\delta$, let $Q_hu(x)$ be the vector with $j$th component $(u(x+he_j)-u(x))/h$ for $x\in V$ and $1\le j\le n$, where $e_j$ is the $j$th standard coordinate vector. Use Euclidean length for vectors and Lebesgue measure for integration. If some finite $A\ge 0$ satisfies

$$
\left(\int_V |Q_hu(x)|^p\,dx\right)^{1/p}\le A
$$

for every such $h$, then there is a measurable vector field $v:V\to\mathbb R^n$ with $\left(\int_V |v(x)|^p\,dx\right)^{1/p}\le A$ such that

$$
\int_V u\,\partial_j\varphi\,dx=-\int_V v_j\varphi\,dx
$$

for every smooth real test function $\varphi$ compactly supported in $V$ and every $1\le j\le n$. Thus $v$ is the weak gradient of the restriction of $u$ to $V$.

## Depends on

- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Haar measure](../../../MeasureTheory/haar-measure/is-haar-measure.md)

## Sources

- Juha Kinnunen, Sobolev Spaces, Department of Mathematics, Aalto University, 2026 edition, https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf, §2.5, Definition 2.31 and Theorem 2.32(2), p. 51; proof on pp. 53–54.
