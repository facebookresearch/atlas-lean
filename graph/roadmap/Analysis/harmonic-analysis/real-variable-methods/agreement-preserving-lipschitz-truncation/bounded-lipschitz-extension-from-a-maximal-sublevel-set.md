# Bounded Lipschitz extension from a maximal sublevel set

Fix a measurable representative of a real $u\in W^{1,p}(\mathbb R^n)$, $1<p<\infty$. For the Euclidean length $|\nabla u|$ of the weak gradient, write $M(|\nabla u|)(x)=\sup_{r>0}|B(x,r)|^{-1}\int_{B(x,r)}|\nabla u(y)|\,dy$, using Lebesgue measure and open balls centered at $x$. For $\lambda>0$ put

$$
E_\lambda=\{x:|u(x)|\le\lambda\}\cap\{x:M(|\nabla u|)(x)\le\lambda\}.
$$

There are a dimension-dependent constant $C(n)$ and a single null set $N$ such that for every $\lambda>0$ the restriction of $u$ to $E_\lambda\setminus N$ has a global extension $v_\lambda:\mathbb R^n\to\mathbb R$ satisfying

$$
|v_\lambda(x)-v_\lambda(y)|\le C(n)\lambda|x-y|,\qquad |v_\lambda(x)|\le\lambda
\quad(x,y\in\mathbb R^n).
$$

The extension agrees with $u$ at **every** point of $E_\lambda\setminus N$. To construct it, extend the restriction with its Lipschitz bound, then clip the extension to $[-\lambda,\lambda]$. Clipping preserves these values because of the first condition defining $E_\lambda$.

## Depends on

- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md)
- [Euclidean space $\mathbb{R}^n$](../../../function-spaces/sobolev-embedding-theorem/e.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)

## Expansion

Supply the common-null-set two-point gradient estimate of Theorem 5.37 and its use with the real Lipschitz extension of Theorem 5.59 in Step 1 of Theorem 5.61.

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§5.6, Theorem 5.61, proof, Step 1, p. 154](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=157); [Theorem 5.37, pp. 144–145](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=147) and [Theorem 5.59, pp. 153–154](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=156).
