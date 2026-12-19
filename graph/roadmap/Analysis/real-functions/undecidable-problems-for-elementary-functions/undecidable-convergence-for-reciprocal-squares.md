# Convergence of improper integrals of sine expressions is undecidable

No algorithm decides, for the integer parameter a, whether the improper integral over ℝ of 1/((x² + 1) F_a(x)²) converges, where F_a is the computable family of one-variable sine expressions with undecidable sign behavior.

**Theorem (Wang; π-free form by Laczkovich).** Let $F_a$ ($a \in \mathbb Z$) be the computable family of functions built from the integers and $x$ by addition, multiplication and composition with $\sin$, such that either $F_a > 1$ on $\mathbb R$ or $F_a$ takes values below $-1$ and above $1$, and it is undecidable which. Then it is impossible to decide, given $a$, whether

$$
\int_{-\infty}^{\infty} \frac{dx}{(x^2 + 1)\, F_a(x)^2}
$$

converges.

## Depends on

- [Nonnegativity, positivity and zeros of one-variable sine expressions are undecidable](sign-and-zeros-of-one-variable-sine-terms.md): the computable family $F_a$ and its undecidable sign alternative.
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Improper Riemann integral at a finite singularity](../integration/improper-integrals/improper-riemann-integral-at-a-finite-singularity.md): convergence requires separate finite one-sided limits at each singularity.
- At infinity the two tails must converge separately.

## Proof depends on

- [Comparison test for improper integrals](../integration/improper-integrals/improper-integral-comparison-test.md): comparison with $1/(1+x^2)$ on each tail, reflecting the negative tail.
- The arctangent integral on finite intervals and the boundedness of arctangent; analyticity of sine and closure of real analytic functions under addition, multiplication and composition.
- [Intermediate value theorem](../continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md): a zero between opposite signs.
- [Identity principle for analytic functions on a connected set](../../complex-analysis/analytic-function-spaces/analytic-continuation-and-monodromy/identity-principle-for-analytic-functions.md): excluding local vanishing since $F_a$ is nonzero somewhere on the connected real line.
- [Order of vanishing as a local factorisation](../../complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/local-normal-form-of-holomorphic-functions/analytic-order-eq-nat-cast.md): the finite order at a zero is positive.
- [Two-sided power bounds at finite analytic order](../../calculus-in-normed-spaces/analytic-maps/two-sided-power-bounds-at-finite-analytic-order.md): comparison of the reciprocal square with $|x-x_0|^{-2m}$ off a zero $x_0$ of order $m\ge 1$.
- The power rule for integration on a truncated interval to test divergence at the zero.

## Sources

- Bjorn Poonen, [*Undecidable problems: a sampler*](https://doi.org/10.1017/CBO9780511756306.015), in J. Kennedy (ed.), *Interpreting Gödel: Critical Essays*, Cambridge University Press, 2014, pp. 211–241. Read as [arXiv:1204.0299v2, §9.1.3, p. 15](https://arxiv.org/pdf/1204.0299v2#page=15), discussion of Laczkovich, Theorem 9.4 and the following paragraph for the expression class and the family; [§9.3, Remark 9.6, p. 16](https://arxiv.org/pdf/1204.0299v2#page=16) for this integral and its attribution to Wang.
- Original observation cited by Poonen as [Wan74]: Paul S. Wang, [*The undecidability of the existence of zeros of real elementary functions*](https://doi.org/10.1145/321850.321856), *Journal of the ACM* 21(4), 1974, pp. 586–589 (not read; unverified).
- Mathlib, [`Real.analyticAt_sin`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Deriv.lean#L349-L350) for real sine, [`integral_inv_one_add_sq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Integrals/Basic.lean#L354-L356) and [`Real.arctan_mem_Ioo`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Arctan.lean#L129-L130) for the comparison integral and its bound, and [`integral_zpow`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Integrals/Basic.lean#L167-L170) for powers on intervals away from zero.
