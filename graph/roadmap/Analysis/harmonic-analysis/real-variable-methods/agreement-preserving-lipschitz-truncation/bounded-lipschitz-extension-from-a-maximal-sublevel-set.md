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
- [Centered maximal function on Euclidean space](../sobolev-regularity-of-maximal-functions/centered-maximal-function-on-euclidean-space.md)

## Proof depends on

- [Clipping is 1-Lipschitz](../../../../Biology/cancer-genomics/adaptive-therapy-and-tumour-control/stochastic-free-boundary-tumour-control-model/abs-clip-sub-clip-le.md): apply the real Lipschitz extension theorem to the restriction on $E_\lambda\setminus N$, then clip to $[-\lambda,\lambda]$. Clipping does not increase the Lipschitz constant and fixes every prescribed value there. If the restriction set is empty one may use zero.

## Expansion

Attach the two-point Sobolev estimate of Theorem 5.37 (pp. 144–145), valid for every pair of points outside one common Lebesgue-null set $N$ independent of the threshold. Its proof uses the smooth two-point estimate of Theorem 5.35 (p. 144), density of compactly supported smooth functions in $W^{1,p}(\mathbb R^n)$ (Lemma 1.28), and strong $L^p$ boundedness of the centered maximal operator (Theorem 5.3(2)). The strong bound also ensures that $M(|\nabla u|)$ is finite after enlarging $N$ by a null set. The smooth estimate uses the [ball oscillation bound](ball-oscillation-gradient-potential.md) through Remark 5.23(1); the other input there is Lemma 5.16, which bounds the local gradient potential by a constant times the radius and the centered maximal function. On $E_\lambda\setminus N$, each endpoint maximal term is at most $\lambda$, so the two-point estimate gives a Lipschitz bound of $2C_n\lambda$, where $C_n$ is the dimension-only constant in Theorem 5.37. This is the restriction estimate used in Theorem 5.61, proof Step 1 (p. 154).

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§5.6, Theorem 5.61, proof, Step 1, p. 154](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=157); [Theorem 5.37, pp. 144–145](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=147) and [Theorem 5.59, pp. 153–154](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=156). Definition 5.1, p. 121, uses centered open balls. Pinned Mathlib's [real-valued Lipschitz extension theorem](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/Lipschitz.lean#L306-L315) preserves the constant on arbitrary subsets; it is a proof input, not the Sobolev good-set conclusion.
