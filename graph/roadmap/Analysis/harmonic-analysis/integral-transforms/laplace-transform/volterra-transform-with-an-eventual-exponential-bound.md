# Laplace transform of a Volterra convolution equation

Let $x$ solve the Volterra convolution equation with forcing $f$ and kernel $g$ on $[0,\infty)$. Suppose $f,g,x$ are piecewise continuous and that, for some $M>0$ and $c\in\mathbb R$, their absolute values are bounded by $M e^{ct}$ for all sufficiently large $t$. Write $F,G,X$ for their respective one-sided Laplace transforms.

For real $s>c$ the transformed equation is $X(s)=F(s)+G(s)X(s)$. Thus at such an $s$ with $G(s)\ne1$,

$$
X(s)=\frac{F(s)}{1-G(s)}.
$$

## Depends on

- [Volterra integral equation with a convolution kernel](volterra-equation-with-a-convolution-kernel.md)
- [The one-sided Laplace transform](laplace.md)
- [Convergence of the Laplace transform](laplace-convergent.md)
- [Piecewise Continuous On Nonneg](../../../control-theory/optimal-robust-and-adaptive-control/adaptive-control/piecewise-continuous-on-nonneg.md)
- [Exponential order at positive infinity](../uniqueness-of-laplace-and-mellin-transforms/exponential-order-at-positive-infinity.md)

## Proof depends on

- [Compactness by finite subcovers](../../../../Topology/compactness/compact-subsets/finite-subcover.md): pass from bounds near each point, using the finite one-sided limits and the point value, to one bound on each $[0,T]$ with $T>0$.
- [Almost everywhere strong measurability on a measurable set of continuity](../../../../MeasureTheory/measurable-spaces/strongly-measurable-functions/ae-strong-measurability-on-a-set-of-continuity.md): apply on the complement of the finite set of possible discontinuities in each compact time interval.
- [Lebesgue measure of a closed interval](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/closed-interval.md): compact time intervals have finite measure and singletons are null.
- [Integrability on a finite-measure set from an almost everywhere bound](../../../../MeasureTheory/lp-spaces/criteria-for-lp-membership/integrability-on-a-finite-measure-set-from-a-bound.md): use the compact-interval bound and almost everywhere measurability for each signal extended by zero to negative times.
- [Convergence of the Laplace transform under exponential growth](laplace-convergent-of-is-big-o-exp.md)
- [Additivity of the integral of integrable functions](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md): additivity of the transform.
- [Laplace transform of a causal convolution](laplace-transform-of-a-causal-convolution.md): applied to the signals extended by zero to negative times.

## Expansion

Verify local integrability of the zero extensions, including on compact intervals crossing zero. For each signal, combine the bound on the initial interval with the eventual bound to obtain an estimate on the entire half-line with the same exponent $c$, even when $c<0$. Choose a common constant for the kernel and the unknown. Match the two orders of the convolution integral before applying the causal transform theorem.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.12 (11 December 2026), §4.3, p. 211 (piecewise continuity on a compact interval); §6.1.1, Theorem 6.1.1, p. 295 (linearity); §6.1.2, Theorem 6.1.2, p. 296 and the paragraph after Theorem 6.1.3, p. 297 (eventual bound and convergence for piecewise continuous functions); §6.3.1, (6.2) and its footnote, p. 308, and Theorem 6.3.1 with the preceding identities, p. 309 (zero extension, convolution order and transform); §6.3.3, p. 311, the displays before Example 6.3.5 (equation, transformed identity and quotient).
- Mathlib, [`MeasureTheory.sdiff_null_ae_eq_self`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/OuterMeasure/AE.lean#L231-L232) and [`MeasureTheory.Measure.restrict_congr_set`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Restrict.lean#L104-L105) (restriction after removing a null set).
- Mathlib, [`MeasureTheory.locallyIntegrable_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/LocallyIntegrable.lean#L340-L344 "MeasureTheory.locallyIntegrable_iff") (testing local integrability on compact sets).
