# Pointwise interpolation for Riesz potentials

Let $0<\alpha<n$, $1\le p<n/\alpha$, and $f\in L^p(\mathbb R^n)$. At each $x$ with finite centered maximal value $Mf(x)$, the absolute potential is bounded by

$$
I_\alpha(|f|)(x)\le C(n,\alpha,p)\,\bigl(Mf(x)\bigr)^{1-\alpha p/n}\,\|f\|_{L^p}^{\alpha p/n}.
$$

In particular this bounds $|I_\alpha f(x)|$. Here $Mf(x)=\sup_{s>0}|B(x,s)|^{-1}\int_{B(x,s)}|f(y)|\,dy$ uses all positive-radius Euclidean balls centered at $x$.

## Depends on

- [Euclidean Riesz potential](euclidean-riesz-potential.md): use the unnormalized Euclidean scalar kernel.
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): Lebesgue measure gives the indicated norms.
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md): the maximal operator compares the centered absolute averages over all radii.

## Proof depends on

- [Local Riesz potential bound by ball averages](local-riesz-potential-bound-by-ball-averages.md): the part within distance $r$ costs at most $C r^\alpha Mf(x)$.
- [Hölder's inequality for functions with values in $[0, \infty]$](../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md): for $p>1$ use $p^{\prime}=p/(p-1)$ on the complement of the ball. The radial tail has exponent $(\alpha-n)p^{\prime}+n-1<-1$, yielding $Cr^{\alpha-n/p}\|f\|_p$.
- [Monotonicity of the integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-mono.md): for $p=1$ use the supremum $r^{\alpha-n}$ of the tail kernel instead. For nonzero data choose $r=(\|f\|_p/Mf(x))^{p/n}$ to balance the bounds; if the norm or the maximal value is zero the data vanish almost everywhere.

## Sources

- Juha Kinnunen, [*Sobolev Spaces*, §5.2, “Representation formulas and Riesz potentials”](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=132), Department of Mathematics, Aalto University, 2026, proof of Theorem 5.17, printed pp. 129–130, especially (5.18) on p. 130, and the $p=1$ version in Remark 5.19, p. 130.
- For the polar integral of the tail kernel, see [integration of a radial function](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Constructions/HaarToSphere.lean#L297 "MeasureTheory.integral_fun_norm_addHaar"). For the kernel power cut off to the complement of the ball, [radial integrability](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Constructions/HaarToSphere.lean#L256-L257) follows from $(\alpha-n)p^{\prime}+n-1<-1$.
