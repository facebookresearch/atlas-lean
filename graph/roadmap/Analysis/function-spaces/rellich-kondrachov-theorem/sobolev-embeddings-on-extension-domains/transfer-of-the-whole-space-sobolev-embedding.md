# Transfer of the whole-space Sobolev embedding

Let $1\le p<n$, set $p^*=np/(n-p)$, and let $\Omega\subseteq\mathbb R^n$ be an extension domain for $W^{1,p}$. For $p\le q\le p^*$ and $u\in W^{1,p}(\Omega)$,

$$
\|u\|_{L^q(\Omega)}\le C(n,p,\Omega)\,\|u\|_{W^{1,p}(\Omega)}.
$$

Neither boundedness nor connectedness of $\Omega$ is assumed. This is an estimate with the full Sobolev norm, not a gradient-only estimate for $u$.

## Depends on

- [First-order Sobolev extension domain](first-order-sobolev-extension-domain.md)
- [Sobolev class `W^{k,p}(U)`](../../sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)
- [Sobolev norm `‖f‖_{W^{k,p}(U)}`](../../sobolev-classes-on-space-time-cylinders/sobolev-norm.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Gagliardo–Nirenberg–Sobolev inequality on Euclidean space](../../sobolev-spaces-and-variational-foundations/gagliardo-nirenberg-sobolev-inequality-rn.md): apply the whole-space critical inequality to $Eu$. At the other endpoint $q=p$ its $L^p$ norm is part of its Sobolev norm.
- [Hölder's inequality for functions with values in $[0, \infty]$](../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md): for $p<q<p^*$ interpolate the two whole-space endpoint bounds with $1/q=\theta/p+(1-\theta)/p^*$, as in Corollary 3.5.
- [Monotonicity of the integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-mono.md): restriction cannot increase the integral of $|Eu|^q$, and $Eu=u$ almost everywhere on $\Omega$. The critical and $p$ endpoints on the whole space have constants independent of $q$; interpolation is bounded by the larger endpoint constant. Finally use the bound for the extension operator.

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§3.6, Theorem 3.43 and proof, pp. 84–85](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=87); [Corollary 3.5, whole-space estimate, p. 66](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=69).
- Related pinned Mathlib result: the [whole-space Sobolev inequality for compactly supported $C^1$ functions](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/FunctionalSpaces/SobolevInequality.lean#L602-L607) uses the classical derivative and conjugate exponent, not an extension operator on $\Omega$.

## Related topics

- [Sobolev–Gagliardo–Nirenberg embedding on bounded C¹ domains](../../sobolev-spaces-and-variational-foundations/gagliardo-nirenberg-sobolev-embedding-on-domains.md)
