# Gradient length from centered oscillations

Let $u:\mathbb R^n\to\mathbb R$ be Lipschitz: there is a finite $L\ge0$ such that $|u(y)-u(x)|\le L|y-x|$ for all $x,y$. At Lebesgue-almost every $x$, the Euclidean length of the gradient satisfies

$$
|\nabla u(x)|=\lim_{r\downarrow0}\;\sup_{y\in B(x,r)}\frac{|u(y)-u(x)|}{r},
\qquad B(x,r)=\{y:|y-x|<r\}.
$$

The gradient here is the vector representing the derivative of $u$ at a differentiability point. In particular, $|\nabla u(x)|\le L$ almost everywhere.

## Depends on

- [Euclidean space $\mathbb{R}^n$](../e.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Least upper bound of a subset](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/supremum.md): for positive $r$ the set of scaled increments is nonempty and bounded by $L$.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): at a differentiability point the linear part of the increment $y-x$ is $\nabla u(x)\cdot(y-x)$.

## Proof depends on

- [Cauchy–Schwarz inequality in an inner product space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): at a differentiability point put $g=\nabla u(x)$. The linear increments divided by $r$ have absolute value at most $|g|$. For $g\ne0$, points $x+(1-\delta)rg/|g|$ with $0<\delta<1$ approach that bound from within the open ball; for $g=0$ it is zero. By differentiability, for every $\varepsilon>0$ the remainder has magnitude at most $\varepsilon|y-x|\le\varepsilon r$ throughout every sufficiently small ball. The two suprema therefore differ by at most $\varepsilon$. Rademacher’s theorem supplies almost every base point.

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§3.4, Lemma 3.34, equation (3.35), pp. 81–82](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=84), and [Remark 3.38, p. 82](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=85); [§3.3, Definition 3.26, p. 78](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=81) for the linear approximation. The almost-everywhere differentiability input is Corollary 3.32, p. 81; pinned Mathlib proves [Rademacher’s theorem for Lipschitz maps](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Rademacher.lean#L384-L389).
