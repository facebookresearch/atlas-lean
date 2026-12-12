# Critical mean oscillation on connected extension domains

Let $1<p<n$, $p^*=np/(n-p)$, and let $\Omega\subseteq\mathbb R^n$ be a nonempty, bounded, **connected** extension domain for $W^{1,p}$. For every real $u\in W^{1,p}(\Omega)$, write $u_\Omega=|\Omega|^{-1}\int_\Omega u\,dx$ for its Lebesgue mean. Then

$$
\|u-u_\Omega\|_{L^{p^*}(\Omega)}\le C(n,p,\Omega)\,\|\nabla u\|_{L^p(\Omega)}.
$$

The norms here use integrals, not averages. In particular a mean-zero function needs no zeroth-order term on the right.

## Depends on

- [First-order Sobolev extension domain](first-order-sobolev-extension-domain.md)
- [Sobolev class `W^{k,p}(U)`](../../sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)
- [Weak derivative of order `m` on a set](../../sobolev-classes-on-space-time-cylinders/is-weak-deriv-on.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Spatial mean](../../sobolev-classes-on-space-time-cylinders/spatial-mean.md)
- [Connected space](../../../../Topology/general-topology/connectedness/connected-space.md)

## Proof depends on

- [Transfer of the whole-space Sobolev embedding](transfer-of-the-whole-space-sobolev-embedding.md): apply the critical continuous embedding to $u-u_\Omega$. It remains to control its $L^p$ norm by its gradient.
- [Rellich compactness on bounded extension domains](rellich-compactness-on-bounded-extension-domains.md): if that control failed, normalize mean-zero $v_i$ to $\|v_i\|_p=1$ with $\|\nabla v_i\|_p\to0$. This bounded Sobolev sequence has a subsequence strongly convergent in $L^p$ to $v\in W^{1,p}(\Omega)$.
- [Completeness of Sobolev spaces on open domains](../../sobolev-spaces-and-variational-foundations/completeness-of-sobolev-spaces-on-domains.md): use the weak sequential compactness clause for $1<p<\infty$ on a further subsequence. The strong $L^p$ limit identifies its function component, and the gradients converge weakly to the gradient of that same limit.
- [Weak lower semicontinuity of the norm](../../../banach-spaces/duality-and-weak-topologies/weak-topology-and-weak-convergence/norm-le-liminf-norm-of-forall-tendsto.md): after weak Sobolev extraction the gradients converge weakly to $\nabla v$. Its norm is at most their lower limiting norm, zero. No equality of gradient norms under general weak convergence is used.
- [Poincaré–Wirtinger inequality on bounded connected C¹ domains](../../sobolev-spaces-and-variational-foundations/poincare-wirtinger-inequality-on-domains.md): on each interior ball the zero gradient forces $v$ to equal its mean almost everywhere. Use a countable cover by interior balls. Intersecting balls have an open overlap of positive measure and hence the same a.e. constant. Connectedness connects the balls by chains of overlaps, and the countable union of exceptional sets is null.
- [Comparison of $L^p$ seminorms for $p \le q$](../../../../MeasureTheory/lp-spaces/inclusions-between-lp-spaces/finite-measure-spaces/e-lp-norm-le-e-lp-norm-mul-rpow-measure-univ.md): strong $L^p$ convergence implies $L^1$ convergence on $\Omega$, so the mean of $v$ is zero. As a constant it is zero, contradicting its $L^p$ norm one.

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§3.6, Theorem 3.47 and proof, pp. 90–91](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=93).
