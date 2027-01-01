# Local circle submeans characterize extended-real subharmonicity

Let $U\subseteq\mathbb C$ be open and $u:U\to[-\infty,\infty)$ upper semicontinuous. Then $u$ is subharmonic if and only if every $p\in U$ has a radius $R_p>0$ with the open disc $\Delta_{R_p}(p)=\{z:|z-p|<R_p\}$ contained in $U$ such that for every $0<r<R_p$,

$$u(p)\le\frac1{2\pi}\int_{-\pi}^{\pi}u(p+re^{i\theta})\,d\theta.$$

The integral may be taken as the upper Darboux integral or as the extended Lebesgue integral; it is not assigned zero when the circle mean is $-\infty$. For a subharmonic function every radius $R_p$ with that open disc in $U$ works for the tests at $r<R_p$.

## Depends on

- [Extended-real subharmonic comparison on an open plane set](harmonic-majorants-on-closed-discs.md)
- [Upper Darboux integral for bounded-above interval data](upper-darboux-integral.md)
- [Open unit disc](../../../complex-analysis/geometric-function-theory/riemann-mapping-theorem/unit-disk.md)
- [Lower Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)

## Proof depends on

- [Dirichlet problem on a disc](../../poisson-integral-formula-on-a-disc/dirichlet-problem-poisson-extension.md): once a continuous boundary majorant has been chosen, extend it harmonically, continuously up to the circle.
- [Mean-value property of harmonic functions, and its converse](../../maximum-principle-for-harmonic-functions/harmonic-on-nhd-iff-forall-average-close.md): use the forward planar circle equality for the harmonic majorant, not a twice differentiable converse for the upper-semicontinuous data.
- [The distance to a set is 1-Lipschitz](../../../../Topology/metric-spaces/distance-to-a-set.md) and [A continuous function attains its minimum on a nonempty compact set](../../../../Topology/compactness/extreme-value-theorem/exists-is-min-on.md): minimize distance to the boundary on the compact positive-maximum set of $u-h$. A small circle about the minimizing point has an outward arc off that set; upper semicontinuity gives a strict deficit on a subarc.
- [Continuous periodic majorants approximate the upper Darboux circle mean](continuous-periodic-circle-majorants.md)

## Expansion


The continuous periodic majorant lemma supplies the boundary data for the upper Darboux proof, both when the mean is finite and when it is $-\infty$. To cover the extended Lebesgue formulation, attach a justification that the two circle means agree for upper-semicontinuous boundary data.

## Related topics

- [Sub-mean-value inequality](../../subharmonic-functions/le-circle-average.md): the continuous finite-valued submean theorem does not give the extended-real converse.
- [Subharmonic functions on the plane](../../subharmonic-functions/is-subharmonic.md): the coordinate predicate takes finite real values on the entire plane and uses all positive radii; its interval integral defaults to zero on a nonintegrable circle. It is not the extended-real test on an arbitrary open set.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf), version 1.10 (November 5, 2026), §7.4.1, Theorem 7.4.3 and its upper Darboux proof, pp. 189–190.
- In the proof on p. 190 Lebl uses the sublevel/superlevel characterization and compact maximum attainment posed in Exercises 7.4.1–2 (p. 188). At the pinned Mathlib version, [UpperSemicontinuousOn.exists_isMaxOn](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Semicontinuity/Basic.lean#L738) gives attainment on a nonempty compact set. [upperSemicontinuousOn_iff_preimage_Ici](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Semicontinuity/Basic.lean#L918) gives relative closedness of the superlevel at the maximum, hence compactness there. [InnerProductSpace.HarmonicContOnCl.circleAverage_eq](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Harmonic/MeanValue.lean#L95) gives the boundary mean for the continuous harmonic majorant, not the submean criterion for the upper-semicontinuous function.
