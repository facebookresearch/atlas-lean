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

## Proof depends on

- [Clipping is 1-Lipschitz](../../../../Biology/cancer-genomics/adaptive-therapy-and-tumour-control/stochastic-free-boundary-tumour-control-model/abs-clip-sub-clip-le.md): apply the real Lipschitz extension theorem to the restriction on $E_\lambda\setminus N$, then clip to $[-\lambda,\lambda]$. Clipping does not increase the Lipschitz constant and fixes every prescribed value there. If the restriction set is empty one may use zero.

## Expansion

Attach the two-point estimate outside one common null set in Theorem 5.37, pp. 144–145: on $E_\lambda\setminus N$ both maximal terms are at most $\lambda$, giving a Lipschitz constant depending only on dimension times $\lambda$.

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§5.6, Theorem 5.61, proof, Step 1, p. 154](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=157); [Theorem 5.37, pp. 144–145](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=147) and [Theorem 5.59, pp. 153–154](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=156). Definition 5.1, p. 121, uses centered open balls. Pinned Mathlib's [real-valued Lipschitz extension theorem](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/Lipschitz.lean#L306-L315) preserves the constant on arbitrary subsets; it is a proof input, not the Sobolev good-set conclusion.
