# Rellich compactness on bounded extension domains

Let $1<p<n$ and $p^*=np/(n-p)$. Let $\Omega\subseteq\mathbb R^n$ be a **bounded** extension domain for $W^{1,p}$. For every sequence $(u_i)$ bounded in $W^{1,p}(\Omega)$ there are a single subsequence $(u_{i_k})$ and a function $u\in W^{1,p}(\Omega)$ such that

$$
\lim_{k\to\infty}\|u_{i_k}-u\|_{L^q(\Omega)}=0
\qquad\text{for every }1\le q<p^*.
$$

The same subsequence works for all the stated exponents. The norm convergence is for the functions, not for their weak gradients.

## Depends on

- [First-order Sobolev extension domain](first-order-sobolev-extension-domain.md)
- [Sobolev class `W^{k,p}(U)`](../../sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)
- [Sobolev norm `‖f‖_{W^{k,p}(U)}`](../../sobolev-classes-on-space-time-cylinders/sobolev-norm.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [First-order Sobolev extension domain](first-order-sobolev-extension-domain.md): extend each term and multiply by one smooth compactly supported cutoff equal to one on a neighborhood of $\overline\Omega$. The resulting $w_i$ have common compact support and a uniform $W^{1,p}(\mathbb R^n)$ bound, by the first-order product rule.
- [Standard Friedrichs mollifier on Euclidean space](../../sobolev-spaces-and-variational-foundations/standard-mollifier-on-euclidean-space.md): for a standard mollifier $\varphi_\varepsilon$, integrating the first derivative along segments gives $\|w_i*\varphi_\varepsilon-w_i\|_p\le C\varepsilon\|\nabla w_i\|_p$. Thus the approximation error tends to zero uniformly in $i$ as $\varepsilon\downarrow0$.
- [Meyers–Serrin theorem (H = W)](../../sobolev-spaces-and-variational-foundations/meyers-serrin-density-theorem.md): the segment calculation can first be done for smooth functions and passed to $W^{1,p}$ by norm approximation and boundedness of convolution on $L^p$.
- [On a compact space an equicontinuous family converges uniformly if and only if it converges pointwise](../../../../Topology/uniform-spaces/pointwise-and-uniform-convergence-of-equicontinuous-families/equicontinuous-family-converges-uniformly-iff-pointwise.md): at fixed $\varepsilon>0$, the mollifications are supported in one compact ball. Hölder applied to $\varphi_\varepsilon$ and to $\nabla\varphi_\varepsilon$ gives uniform bounds on the values and Lipschitz constants at that scale. Extract convergence on a countable dense subset of the ball; equicontinuity gives uniform convergence there. Repeat on nested subsequences for a sequence of scales tending to zero and take the diagonal.
- [$L^p$ is complete for $1 \le p \le \infty$](../../../../MeasureTheory/lp-spaces/completeness-of-lp-spaces/inst-complete-space.md): given an error tolerance, first fix a scale with uniform approximation error below one third of it. The corresponding mollifications are Cauchy in $L^p$ along the diagonal (uniform convergence on a set of finite volume). The original functions are therefore Cauchy in $L^p(\Omega)$ and have a strong limit there.
- [Completeness of Sobolev spaces on open domains](../../sobolev-spaces-and-variational-foundations/completeness-of-sobolev-spaces-on-domains.md): boundedness in $W^{1,p}$ gives a further weak Sobolev subsequence; its function component agrees with the strong $L^p$ limit. Its weak first derivatives are those of the limit.
- [Transfer of the whole-space Sobolev embedding](transfer-of-the-whole-space-sobolev-embedding.md): for $p<q<p^*$ interpolate strong $L^p$ convergence with a uniform $L^{p^*}$ bound on the differences.
- [Comparison of $L^p$ seminorms for $p \le q$](../../../../MeasureTheory/lp-spaces/inclusions-between-lp-spaces/finite-measure-spaces/e-lp-norm-le-e-lp-norm-mul-rpow-measure-univ.md): for $1\le q<p$ use the finite volume of $\Omega$ to bound the $L^q$ difference by $|\Omega|^{1/q-1/p}$ times its $L^p$ difference. Neither argument requires another extraction for $q$.

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§3.6, Theorem 3.44 and proof, pp. 85–89](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=88).

## Related topics

- [Rellich–Kondrachov compactness theorem on bounded C¹ domains](../../sobolev-spaces-and-variational-foundations/rellich-kondrachov-compactness-on-domains.md)
