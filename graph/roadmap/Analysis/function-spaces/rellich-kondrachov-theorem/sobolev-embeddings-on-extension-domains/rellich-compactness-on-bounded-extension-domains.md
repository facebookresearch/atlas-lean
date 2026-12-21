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

- [Smooth cutoffs on `ℝⁿ`](../../../../Probability/stochastic-calculus/fokker-planck-equation/exists-cutoff.md): extend all $u_i$ with the same bounded operator and choose one smooth compactly supported $\eta$ equal to one on a cube containing $\overline\Omega$ in its interior. Testing $D_j(Eu_i)$ against $\eta\varphi$ gives $D_j(\eta Eu_i)=\eta D_j(Eu_i)+(\partial_j\eta)Eu_i$. Boundedness of the cutoff and its derivatives gives the common Sobolev bound and compact support for $w_i=\eta Eu_i$.
- [Standard Friedrichs mollifier on Euclidean space](../../sobolev-spaces-and-variational-foundations/standard-mollifier-on-euclidean-space.md): take the nonnegative kernel of mass one supported at distances at most $\varepsilon$.
- [Hadamard's lemma](../../../real-functions/multivariable-calculus/taylor-expansions-and-second-derivatives/taylor-s-theorem-in-several-variables/eq-add-segment-average-fderiv-apply-sub.md): for smooth $w$, integrate its derivative along the segment from $x$ to $x-h$. For $|h|\le\varepsilon$, the resulting difference is bounded by $\varepsilon\int_0^1|\nabla w(x-th)|\,dt$.
- [Hölder's inequality for functions with values in $[0, \infty]$](../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md): apply the probability-average bound $(\int |g|)^p\le\int |g|^p$ to the segment and kernel averages. At fixed scale, Hölder applied to the translated kernel and its derivatives also gives uniform bounds for the mollified functions and their Lipschitz constants.
- [Tonelli's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md): integrate the power bound in $x$ and use translation invariance of Lebesgue measure. This gives $\|w*\varphi_\varepsilon-w\|_p\le\varepsilon\|\nabla w\|_p$ for smooth $w$; the same averaging bound on $|g|^p$ gives $\|g*\varphi_\varepsilon\|_p\le\|g\|_p$.
- [Meyers–Serrin theorem (H = W)](../../sobolev-spaces-and-variational-foundations/meyers-serrin-density-theorem.md): use smooth approximation in $W^{1,p}(\mathbb R^n)$ and the convolution bound to pass the estimate to each $w_i$. The family error is bounded by $\varepsilon\sup_i\|\nabla w_i\|_p$, not by convergence separately for each $i$.
- [On a compact space an equicontinuous family converges uniformly if and only if it converges pointwise](../../../../Topology/uniform-spaces/pointwise-and-uniform-convergence-of-equicontinuous-families/equicontinuous-family-converges-uniformly-iff-pointwise.md): at a fixed scale the mollifications all vanish outside one compact ball and have uniformly bounded real values and Lipschitz constants there. Arzelà–Ascoli gives a uniformly convergent subsequence on that ball. Take nested subsequences at scales tending to zero, then a diagonal subsequence.
- [$L^p$ is complete for $1 \le p \le \infty$](../../../../MeasureTheory/lp-spaces/completeness-of-lp-spaces/inst-complete-space.md): given an error tolerance, first fix a scale with uniform approximation error below one third of it. The corresponding mollifications are Cauchy in $L^p$ along the diagonal (uniform convergence on a set of finite volume). The original functions are therefore Cauchy in $L^p(\Omega)$ and have a strong limit there.
- [Completeness of Sobolev spaces on open domains](../../sobolev-spaces-and-variational-foundations/completeness-of-sobolev-spaces-on-domains.md): boundedness in $W^{1,p}$ gives a further weak Sobolev subsequence; its function component agrees with the strong $L^p$ limit. Its weak first derivatives are those of the limit.
- [Transfer of the whole-space Sobolev embedding](transfer-of-the-whole-space-sobolev-embedding.md): for $p<q<p^*$ interpolate strong $L^p$ convergence with a uniform $L^{p^*}$ bound on the differences.
- [Comparison of $L^p$ seminorms for $p \le q$](../../../../MeasureTheory/lp-spaces/inclusions-between-lp-spaces/finite-measure-spaces/e-lp-norm-le-e-lp-norm-mul-rpow-measure-univ.md): for $1\le q<p$ use the finite volume of $\Omega$ to bound the $L^q$ difference by $|\Omega|^{1/q-1/p}$ times its $L^p$ difference. Neither argument requires another extraction for $q$.

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§3.6, Theorem 3.44 and proof, pp. 85–89](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=88). The passage back to a Sobolev limit uses [§2.3, Theorem 2.24, p. 45](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=48). For fixed-scale extraction, pinned Mathlib supplies [Arzelà–Ascoli for a compact source, equicontinuous family and compact range bound](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/ContinuousMap/Bounded/ArzelaAscoli.lean#L111-L116).

## Related topics

- [Rellich–Kondrachov compactness theorem on bounded C¹ domains](../../sobolev-spaces-and-variational-foundations/rellich-kondrachov-compactness-on-domains.md)
