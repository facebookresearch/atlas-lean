# Rigidity of all locally absolutely continuous quartic minimizers

Let $v\colon\mathbb R\to\mathbb R$ be absolutely continuous on compact intervals with limits $-1$ at $-\infty$ and $1$ at $+\infty$. Use the almost everywhere derivative in the nonnegative energy

$$
E(v)=\int_{\mathbb R}\left(\frac12(v')^2+\frac14(v^2-1)^2\right)dz\in[0,\infty].
$$

The least energy is $c_0=2\sqrt2/3$. Equality holds exactly for the translates

$$
v(z)=q(z-a),\qquad q(z)=\tanh(z/\sqrt2),\qquad a\in\mathbb R.
$$

There is a quantitative bound without any monotonicity assumption. Every such competitor is bounded and has a zero. If $E(v)$ is finite, put $M=\max(1,\sup_{z\in\mathbb R}|v(z)|)$. For every zero $a$ of $v$ and every $R\ge0$,

$$
\sup_{|z-a|\le R}|v(z)-q(z-a)|
\le e^{\sqrt2 MR}\sqrt{2R\big(E(v)-c_0\big)}.
$$

## Depends on

- [Absolutely continuous function on an interval](../../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)
- [Lebesgue integral](../../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Interface profile](../../../../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/interface-profile.md), for $q$.

## Proof depends on

- [Exact excess and excursion cost of a quartic transition](exact-excess-and-excursion-cost-of-a-quartic-transition.md)
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md)
- [Intermediate value theorem](../../../../../real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md)
- [Extreme value theorem](../../../../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md)
- [Cauchy–Schwarz inequality in an inner product space](../../../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md), on the space of square-integrable functions on a finite interval.
- [Gronwall inequality in integral form](../../../../../ordinary-differential-equations/existence-and-uniqueness-of-solutions/gronwall-inequality/gronwall-inequality-integral-form.md)
- [Derivative of the interface profile](../../../../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/has-deriv-at-interface-profile.md)
- [The interface profile vanishes at the origin](../../../../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/interface-profile-zero.md)
- [The interface profile tends to the tumour phase](../../../../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/tendsto-interface-profile-at-top.md)
- [The interface profile tends to the host phase](../../../../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/tendsto-interface-profile-at-bot.md)

## Expansion

- Compare the first-order equations in integral form on both sides of a chosen zero. Distinguish the finite-energy estimate from the characterization of equality.

## Related topics

- [Equipartition of energy along the profile](../../../../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/deriv-interface-profile-sq.md)
- [Picard–Lindelöf theorem with an explicit existence interval](../../../../../ordinary-differential-equations/existence-and-uniqueness-of-solutions/picard-iteration/picard-lindelof-theorem.md)
- [Uniqueness of the interface profile](../../../../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/eq-interface-profile.md): uniqueness for the classical second-order equation with a prescribed zero.
- [Coexistence, width and tension of a planar interface](binary-fluid-demixing/planar-interface.md)

## Sources

- ATLAS, [Interface profile](../../../../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/interface-profile.md), for the definition only.
- The characterization of the minimizers and the quantitative estimate are derived here.
