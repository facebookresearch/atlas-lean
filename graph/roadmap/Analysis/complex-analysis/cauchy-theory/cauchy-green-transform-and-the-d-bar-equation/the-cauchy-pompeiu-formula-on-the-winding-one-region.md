# The Cauchy–Pompeiu formula on the winding-one region

Let $\Gamma$ be a plane cycle: a finite integer chain of piecewise $C^1$ paths equivalent, by integration against continuous functions, to an integer combination of closed paths. The paths are regular on their smooth pieces, up to the one-sided endpoints. Suppose that at every $z$ off its trace the winding number

$$n(\Gamma;z)=\frac{1}{2\pi i}\int_\Gamma\frac{d\zeta}{\zeta-z}$$

is either zero or one. Let $U$ consist of the points off the trace with winding number one. If $f$ is complex-valued and continuously differentiable over $\mathbb R$ on a neighborhood of $U\cup\operatorname{trace}(\Gamma)$, then at each $z\in U$,

$$f(z)=\frac{1}{2\pi i}\int_\Gamma\frac{f(\zeta)}{\zeta-z}\,d\zeta-\frac{1}{\pi}\int_U\frac{(\partial f/\partial\bar\zeta)(\zeta)}{\zeta-z}\,dA(\zeta).$$

Here $dA$ is ordinary planar area. The second integral is the limit obtained by removing a disc centered at $z$ and shrinking its radius to zero. If $f$ is holomorphic, the area term vanishes.

## Depends on

- [Cauchy-type integral of a continuous density](../winding-numbers-of-closed-piecewise-c1-paths/cauchy-type-integral-of-a-continuous-density.md): the contour integral on a chain is the signed sum of the integrals along its oriented paths; the winding number uses constant density one and the factor $1/(2\pi i)$.
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): the regularity hypothesis is real $C^1$, not complex differentiability.
- [The Wirtinger derivative with respect to z̄](../../several-complex-variables/hartogs-extension-theorem/bar-deriv.md): the area density uses the barred Wirtinger derivative of $f$.
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md): integrate the complex density with respect to two-dimensional Lebesgue measure.

## Proof depends on

- [First derivative of a Cauchy-type integral](../winding-numbers-of-closed-piecewise-c1-paths/first-derivative-of-a-cauchy-type-integral.md): with constant density one, each contour summand is continuous off its trace. The cycle index is therefore continuous there, and being zero or one it is locally constant. This permits a closed disc about the evaluation point contained in $U$.
- [Winding number of a circle around an exterior point](../winding-numbers-of-closed-piecewise-c1-paths/winding-number-circle-path-of-not-mem-cl.md): the positive circle has index zero outside its closed disc and one inside (interior calculation cited below). Subtracting it leaves index one on $U\setminus\overline{\Delta_r(z)}$ and zero elsewhere off the new trace. It is this cycle to which the held Green theorem applies.
- [Cauchy-type integrals vanish at infinity](../winding-numbers-of-closed-piecewise-c1-paths/tendsto-curve-integral-div-sub-cocompact.md): the finite signed sum tends to zero at infinity, so its zero-or-one index eventually vanishes. Thus $U$ is bounded and $\overline U\subset U\cup\operatorname{trace}(\Gamma)$ by local constancy. The barred derivative is bounded on this compact closure; the only area-integrability issue is the reciprocal singularity at $z$.
- [Leibniz rule for Wirtinger derivatives](../../several-complex-variables/wirtinger-derivatives-and-the-cauchy-green-trans/bar-deriv-along-fun-mul.md): away from $z$ the factor $1/(\zeta-z)$ is holomorphic in $\zeta$. Its barred derivative vanishes when Green’s formula is applied after excision.
- [Curve Integral circle Path](../winding-numbers-of-closed-piecewise-c1-paths/curve-integral-circle-path.md): parametrizing the positively oriented inner circle turns its Cauchy integral, divided by $2\pi i$, into the circle average of $f$, which tends to $f(z)$ by continuity.
- [Locally Integrable cauchy Green Kernel](locally-integrable-cauchy-green-kernel.md): the translated reciprocal kernel is locally integrable. The barred derivative is bounded near $z$, so removing the small disc gives the stated improper integral.
- [Vanishing of the Wirtinger derivative at points of complex differentiability](../../several-complex-variables/hartogs-extension-theorem/bar-deriv-eq-zero-of-differentiable-at.md): this removes the area term in the holomorphic case.
- [The Cauchy–Pompeiu identity after disc excision](cauchy-pompeiu-identity-after-disc-excision.md): gives the contour–area identity at a fixed positive radius, before taking the circle-average and area-integral limits.

## Expansion


The disc-excision identity gives the finite-radius step in Lebl’s proof of Theorem 4.6.3 (§4.6.2, pp. 115–116). The remaining prerequisite is a proof of [Green’s identities on the winding-one region of a plane cycle](green-identities-on-the-winding-one-region-of-a-cycle.md) in the cycle generality used there; Lebl states this version without proof (§4.6.1, Theorem 4.6.1, p. 114).

## Related topics

- [The Cauchy–Pompeiu formula](cauchy-green-transform-bar-deriv.md): the whole-plane compact-support formula is recovered on a circle large enough to contain the support and the evaluation point. The boundary integral there vanishes.
- [Green's theorem](../../../real-functions/multivariable-calculus/integration-in-several-variables/greens-theorem.md): this base statement assumes one simple positively oriented boundary; it is not the cycle version required after excising a disc.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=115), v1.10 (November 5, 2026), §4.6.2, Theorem 4.6.3 and its proof, printed pp. 115–116. The proof applies [§4.6.1, Theorem 4.6.1, p. 114](https://www.jirka.org/ca/ca.pdf#page=114) to the original cycle minus a small positive circle. Integrability of the area term is asserted on p. 115; its verification is posed as an exercise in Exercise 4.6.3 there. For the cycle index see [§4.1, Definition 4.1.1 and Proposition 4.1.2, p. 94](https://www.jirka.org/ca/ca.pdf#page=94).
- For constancy off the trace and vanishing on the unbounded component, see Lebl, [Proposition 4.1.3, pp. 95–96](https://www.jirka.org/ca/ca.pdf#page=95). Pinned Mathlib supplies the [reciprocal integral for a point inside the circle](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/CircleIntegral.lean#L745-L747) and the [normalized center integral as a circle average](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/CircleAverage.lean#L94-L99).
