# Comparison of the control norm with the Sobolev norm

For $1<p<\infty$, the whole-space Hajłasz–Sobolev norm and the weak-derivative Sobolev norm are equivalent. More precisely, the spaces $M^{1,p}(\mathbb R^n)$ and $W^{1,p}(\mathbb R^n)$ consist of the same real $L^p$ classes, and there is $C=C(n,p)\ge1$ such that every $u$ in this common space satisfies

$$
C^{-1}\|u\|_{W^{1,p}}
\le \|u\|_{L^p}+\inf_{g\in\mathcal D(u)\cap L^p}\|g\|_{L^p}
\le C\|u\|_{W^{1,p}}.
$$

The infimum ranges over all nonnegative measurable $L^p$ controls for which $|u(x)-u(y)|\le |x-y|(g(x)+g(y))$ for every pair of distinct points off one Lebesgue-null set. Here $\|u\|_{W^{1,p}}=(\|u\|_p^p+\sum_{j=1}^n\|D_j u\|_p^p)^{1/p}$, with $D_j u$ the first weak partial derivatives.

## Depends on

- [The infimum norm of two-point controls](the-infimum-norm-of-two-point-controls.md)
- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../sobolev-embedding-theorem/mem-sobolev-wk.md)
- [Sobolev norm `‖f‖_{W^{k,p}(U)}`](../sobolev-classes-on-space-time-cylinders/sobolev-norm.md): on the whole space at order one this page uses the sum of the component $L^p$ norms. It is equivalent, by the finite-dimensional norm comparison, to the $p$-sum displayed here.
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on


- [Haar measure](../../../MeasureTheory/haar-measure/is-haar-measure.md): for each fixed displacement, translating the null set of a control preserves nullity and translating the control preserves its Lebesgue norm.
- [Triangle inequality for the $L^p$ seminorm](../../../MeasureTheory/lp-spaces/triangle-inequality-for-lp-seminorms/e-lp-norm-add-le.md): bound the norm of the translated difference of the function by the displacement length times the sum of the two control norms; the difference-quotient criterion then bounds the Sobolev norm for every admissible control.
- [The maximal gradient supplies a Sobolev two-point control](sobolev-maximal-gradient-estimate.md)
- [Strong $L^p$ bound for centered maximal averages](../../harmonic-analysis/real-variable-methods/level-set-bounds-for-centered-maximal-averages/strong-lp-bound-for-centered-maximal-averages.md)
- [Bounded difference quotients give a weak gradient](../sobolev-characterization-by-difference-quotients/bounded-difference-quotients-give-a-weak-gradient.md)

## Sources


- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§5.4, Theorem 5.41, p. 145 and proof on p. 146](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=148). For the first-order norm convention and its equivalent alternatives see Remark 1.9(2)–(3), p. 5.
- Juha Kinnunen, Sobolev Spaces, Department of Mathematics, Aalto University, 2026 edition, https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf, §5.1, Theorem 5.3(2), p. 122.

