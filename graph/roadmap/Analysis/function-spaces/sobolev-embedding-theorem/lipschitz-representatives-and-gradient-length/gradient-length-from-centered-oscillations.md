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
- [Complete lattice](../../../../Order/lattices-boolean-algebras/complete-lattice.md)

## Proof depends on

- [Cauchy–Schwarz inequality in an inner product space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): bounds the linear part of the increment by the gradient length times the distance.

## Expansion

Supply almost-everywhere differentiability from Corollary 3.32 and the uniform first-order remainder estimate (3.37) used in Lemma 3.34 (pp. 81–82).

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§3.4, Lemma 3.34, equation (3.35), pp. 81–82](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=84), and [Remark 3.38, p. 82](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=85); [§3.3, Definition 3.26, p. 78](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=81) for the linear approximation.
