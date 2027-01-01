# Comparison of a Whitney average with a nearby good point

**Lemma (Kinnunen, §5.6, Step 1, (5.63)–(5.64), p. 158).** Let $u\in W^{1,p}(\mathbb R^n)$ be real valued, with $1<p<\infty$, and let $\lambda>0$. Write $M(|\nabla u|)(z)$ for the supremum of the averages of $|\nabla u|$ over open balls centered at $z$. Put $E_\lambda=\{z:M(|\nabla u|)(z)\le\lambda\}$ and $O_\lambda=\mathbb R^n\setminus E_\lambda$. Let $Q_i$ be open Whitney cubes for $O_\lambda$, with side lengths $\ell_i$, $4Q_i\subset O_\lambda$, and diameters comparable to their distances from $E_\lambda$, with constants depending only on $n$. Dilations are concentric. Let $\phi_i$ be the associated locally finite nonnegative smooth partition of unity on $O_\lambda$, with each $\phi_i$ compactly supported in the open cube $2Q_i$. For a measurable set $A$ of finite positive Lebesgue measure, write $u_A=|A|^{-1}\int_A u$. Define $w_\lambda(x)=\sum_i\phi_i(x)u_{2Q_i}$ on $O_\lambda$.

Suppose $x\in O_\lambda$ and $z\in E_\lambda$ is a Lebesgue point of $u$ with $|x-z|\le 2\operatorname{dist}(x,E_\lambda)$. Write $u^*(z)$ for the limit of the ball averages at $z$. There is a constant $C(n)>0$ depending only on $n$ such that

$$
|w_\lambda(x)-u^*(z)|\le C(n)\lambda\operatorname{dist}(x,E_\lambda).
$$

For an active index, meaning $\phi_i(x)\ne0$, we have $x\in 2Q_i$. The buffer $4Q_i\subset O_\lambda$ gives $\ell_i\le\operatorname{dist}(x,E_\lambda)$. The Whitney distance comparison and the triangle inequality give the reverse bound up to a dimensional constant. Thus $2Q_i$ lies in an open ball $B_i$ centered at $z$ with radius $r_i$ a fixed dimensional multiple of $\ell_i$, and $|B_i|/|2Q_i|$ is bounded in terms of $n$.

Write $u_1^\#(z)=\sup_{r>0}(r|B(z,r)|)^{-1}\int_{B(z,r)}|u-u_{B(z,r)}|$. Split the difference $u^*(z)-u_{2Q_i}$ at $u_{B_i}$. The concentric-ball estimate bounds $|u^*(z)-u_{B_i}|$ by $C(n)r_i u_1^\#(z)$. Averaging $|u-u_{B_i}|$ over $2Q_i$ bounds $|u_{2Q_i}-u_{B_i}|$ by $(|B_i|/|2Q_i|)r_i u_1^\#(z)$. The centered sharp maximal bound gives $u_1^\#(z)\le C(n)M(|\nabla u|)(z)\le C(n)\lambda$. Each active mean therefore differs from $u^*(z)$ by at most a dimensional constant times $\lambda\operatorname{dist}(x,E_\lambda)$. The nonnegative weights sum to one, giving the same bound for their weighted average.

## Depends on

- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)

## Proof depends on

- [Concentric ball averages at a Lebesgue point](concentric-ball-averages-at-a-lebesgue-point.md): bounds the difference from the precise value to the enclosing ball mean.
- [Centered sharp maximal bound by the gradient maximal function](centered-sharp-maximal-bound-by-the-gradient-maximal-function.md): converts the oscillation bound to a bound by the gradient threshold at $z$.

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§5.6, Whitney partition construction, p. 157](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=160) and [Step 1, (5.63)–(5.64), p. 158](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=161).
