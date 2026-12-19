# Convergence of improper integrals of sine expressions is undecidable

No algorithm decides, for the integer parameter a, whether the improper integral over ℝ of 1/((x² + 1) F_a(x)²) converges, where F_a is the computable family of one-variable sine expressions with undecidable sign behavior.

**Theorem.** Let $F_a$ ($a \in \mathbb Z$) be the computable family of functions built from the integers and $x$ by addition, multiplication and composition with $\sin$, such that either $F_a > 1$ on $\mathbb R$ or $F_a$ takes values below $-1$ and above $1$, and it is undecidable which. Then it is impossible to decide, given $a$, whether

$$
\int_{-\infty}^{\infty} \frac{dx}{(x^2 + 1)\, F_a(x)^2}
$$

converges. Here convergence means ordinary improper convergence: the two tails at $-\infty$ and $+\infty$ must have finite limits separately, and at every finite singularity the two one-sided integrals must also converge separately. A symmetric principal value does not suffice.

## Depends on

- [Nonnegativity, positivity and zeros of one-variable sine expressions are undecidable](sign-and-zeros-of-one-variable-sine-terms.md): the computable family $F_a$ and its undecidable sign alternative.
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Improper Riemann integral at a finite singularity](../integration/evaluations-of-definite-and-improper-integrals/improper-integrals/improper-riemann-integral-at-a-finite-singularity.md): convergence requires separate finite one-sided limits at each singularity.

## Proof depends on

- [Comparison test for improper integrals](../integration/evaluations-of-definite-and-improper-integrals/improper-integrals/improper-integral-comparison-test.md): comparison with $1/(1+x^2)$ on each tail, reflecting the negative tail.
- [Arctangent integral](../../complex-analysis/cauchy-theory/contour-integrals-over-rectangles/integral-div-add-sq.md): with $d=1$, the integral of $1/(1+x^2)$ from $a$ to $b$ is $\arctan b-\arctan a$.
- `Real.tendsto_arctan_atBot` and `Real.tendsto_arctan_atTop` for the limits of arctangent at the two ends.
- `analyticAt_const` and `analyticAt_id` for the integer constants and the variable; `AnalyticAt.add` and `AnalyticAt.mul` for sums and products.
- `Real.analyticAt_sin` for the outer function in a sine expression.
- [Substitution preserves local analyticity](../../calculus-in-normed-spaces/analytic-maps/composition-of-analytic-maps/substitution-preserves-local-analyticity.md): `AnalyticAt.comp` for composition with real sine.
- `AnalyticAt.continuousAt` for continuity at every real point.
- [Intermediate value theorem](../continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md): a zero between opposite signs.
- [Identity principle for analytic functions on a connected set](../../complex-analysis/analytic-function-spaces/analytic-continuation-and-monodromy/identity-principle-for-analytic-functions.md): excluding local vanishing since $F_a$ is nonzero somewhere on the connected real line.
- [Order of vanishing as a local factorisation](../../complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/local-normal-form-of-holomorphic-functions/analytic-order-eq-nat-cast.md): the finite order at a zero is positive.
- [Two-sided power bounds at finite analytic order](../../calculus-in-normed-spaces/analytic-maps/two-sided-power-bounds-at-finite-analytic-order.md): comparison of the reciprocal square with $|x-x_0|^{-2m}$ off a zero $x_0$ of order $m\ge 1$.
- `integral_zpow` for exponent $-2m\ne -1$ on $[\varepsilon,\delta]$ with $0<\varepsilon<\delta$: the truncated power integral is $(\varepsilon^{1-2m}-\delta^{1-2m})/(2m-1)$.

## Expansion

Link the limits of arctangent at both ends, the analytic base cases and closure under sums and products, real sine analyticity, continuity of analytic functions and the integral of an integer power away from zero. The proof list names the precise inputs.

## Sources

- Bjorn Poonen, [*Undecidable problems: a sampler*](https://doi.org/10.1017/CBO9780511756306.015), in J. Kennedy (ed.), *Interpreting Gödel: Critical Essays*, Cambridge University Press, 2014, pp. 211–241. Read as [arXiv:1204.0299v2, §9.1.3, p. 15](https://arxiv.org/pdf/1204.0299v2#page=15), discussion of Laczkovich’s removal of $\pi$, Theorem 9.4 and the following paragraph for the sign family; [§9.3, Remark 9.6, p. 16](https://arxiv.org/pdf/1204.0299v2#page=16) for the integral observation, which Poonen credits to Wang.
- Original observation cited by Poonen as [Wan74]: Paul S. Wang, [*The undecidability of the existence of zeros of real elementary functions*](https://doi.org/10.1145/321850.321856), *Journal of the ACM* 21(4), 1974, pp. 586–589 (not read; unverified).
- Mathlib, [`Real.analyticAt_sin`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Deriv.lean#L349-L350) for real sine, [`integral_inv_one_add_sq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Integrals/Basic.lean#L354-L356) and [`Real.arctan_mem_Ioo`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Arctan.lean#L129-L130) for the comparison integral and its bound, and [`integral_zpow`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Integrals/Basic.lean#L167-L170) for powers on intervals away from zero.
- Mathlib, [`analyticAt_const`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/Constructions.lean#L55-L56), [`analyticAt_id`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/Linear.lean#L158-L159), [`AnalyticAt.add`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/Constructions.lean#L112-L115), [`AnalyticAt.mul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/Constructions.lean#L651-L653), [`AnalyticAt.comp`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/Composition.lean#L861-L863) and [`AnalyticAt.continuousAt`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/Basic.lean#L1047-L1049).
- Mathlib, [the limits of arctangent at both ends of the real line](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Arctan.lean#L192-L196).
