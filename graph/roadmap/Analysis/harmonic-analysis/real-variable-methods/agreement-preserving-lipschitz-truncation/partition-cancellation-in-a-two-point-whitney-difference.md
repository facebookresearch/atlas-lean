# Partition cancellation in a two-point Whitney difference

**Lemma (Kinnunen, §5.6, Step 3, (5.66), p. 159).** Let $u\in W^{1,p}(\mathbb R^n)$ be real valued, with $1<p<\infty$, and let $\lambda>0$. Put $E_\lambda=\{z:M(|\nabla u|)(z)\le\lambda\}$ and $O_\lambda=\mathbb R^n\setminus E_\lambda$, where $M(|\nabla u|)(z)$ is the supremum of the averages of $|\nabla u|$ over open balls centered at $z$. Let $Q_i$ be open Whitney cubes for $O_\lambda$ with side lengths $\ell_i$ and concentric open doubles $2Q_i$. Let $\phi_i$ be the associated locally finite partition of unity on $O_\lambda$, smooth and compactly supported in $2Q_i$, with $|\nabla\phi_i|$ bounded by a dimensional constant times $\ell_i^{-1}$. Write $u_{2Q_i}=|2Q_i|^{-1}\int_{2Q_i}u$ and $w_\lambda(t)=\sum_i\phi_i(t)u_{2Q_i}$ for $t\in O_\lambda$.

Let $x,y\in O_\lambda$ satisfy $|x-y|<\max\{\operatorname{dist}(x,E_\lambda),\operatorname{dist}(y,E_\lambda)\}$. Choose $z\in E_\lambda$ with $|x-z|\le 2\operatorname{dist}(x,E_\lambda)$ and fix a real representative value $u(z)$ there. For $t\in O_\lambda$, put $I(t)=\{i:t\in 2Q_i\}$. There is a dimensional constant $C(n)>0$ such that

$$
|w_\lambda(x)-w_\lambda(y)|\le C(n)|x-y|\sum_{i\in I(x)\cup I(y)}\frac{|u_{2Q_i}-u(z)|}{\ell_i}.
$$

Both partition sums equal one, so subtracting $u(z)$ from every cube mean leaves the difference unchanged. Only indices in $I(x)\cup I(y)$ contribute. Compact support in the open cube $2Q_i$ gives a smooth zero extension of each $\phi_i$ with the same gradient bound on all of $\mathbb R^n$. Applying that bound along the segment gives $|\phi_i(x)-\phi_i(y)|\le C(n)|x-y|/\ell_i$ even if the segment leaves $O_\lambda$.

## Depends on

- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Existence of smooth partitions of unity](../../../../Geometry/differential-geometry/differentiable-manifolds/smooth-bump-functions-and-partitions-of-unity/partition-of-unity-existence.md)

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§5.6, Whitney partition construction, p. 157](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=160), and [Step 3, (5.66), p. 159](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=162).
