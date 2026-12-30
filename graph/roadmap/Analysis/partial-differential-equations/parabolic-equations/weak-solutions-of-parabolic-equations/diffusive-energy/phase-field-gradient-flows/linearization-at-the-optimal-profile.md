# Linearization of the double-well equation at the optimal profile

Let $F(s) = \frac14 (s^2 - 1)^2$, let $q(z) = \tanh(z / \sqrt 2)$ be the [interface profile](../../../../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/interface-profile.md), and for a function $w$ on $\mathbb R$ let

$$
L w = - w'' + F''(q)\, w, \qquad F''(q) = 3 q^2 - 1 .
$$

1. **Kernel.** $L q' = 0$, and every bounded $w \in C^2(\mathbb R)$ with $L w = 0$ is a multiple of $q'$.
2. **Spectral gap.** For every real $w \in H^1(\mathbb R)$

    $$
    \int_{\mathbb R} \bigl( (w')^2 + F''(q)\, w^2 \bigr) dz \ge 0 ,
    $$

    and if $\int_{\mathbb R} w q' \, dz = 0$, then the left side is at least $\frac32 \int_{\mathbb R} w^2\, dz$. The constant $\frac32$ is attained by $w(z) = q(z) \operatorname{sech}(z / \sqrt 2)$.
3. **Solvability.** Let $g \colon \mathbb R \to \mathbb R$ be bounded and continuous. The equation $L w = g$ has a bounded solution $w \in C^2(\mathbb R)$ if and only if

    $$
    \int_{\mathbb R} g\, q' \, dz = 0 ,
    $$

    and then the bounded solutions differ by multiples of $q'$.

## Depends on

- [Interface profile](../../../../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/interface-profile.md), for $q$

## Proof depends on

- [Derivative of the interface profile](../../../../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/has-deriv-at-interface-profile.md), for $q'=(1-q^2)/\sqrt2$, hence $0<q'\le1/\sqrt2$ and $q''=-\sqrt2\,qq'$.
- [The interface profile solves the heteroclinic equation](../../../../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/has-deriv-at-deriv-interface-profile.md), for $q''=q^3-q$, which differentiates to $q'''=F''(q)\,q'$.
- [The interface profile tends to the tumour phase](../../../../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/tendsto-interface-profile-at-top.md) and [the host phase](../../../../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/tendsto-interface-profile-at-bot.md), for $q\to\pm1$ at $\pm\infty$, hence $\int_{-\infty}^zq'=1+q(z)$, $\int_z^\infty q'=1-q(z)$ and $q'\to0$, $q''\to0$.
- [Integral of a derivative on an ordered interval](../../../../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md), for integration by parts of compactly supported smooth functions and for integrating $q'$, $w'$ and the Wronskian.
- [Derivative of an interval integral at the upper endpoint](../../../../../../Analysis/real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md), for the derivatives of the primitives $G$ and $\varphi$ in the solution formula.
- [Constancy from a zero right derivative](../../../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/constancy-from-a-zero-right-derivative.md), for $w/q'$ constant when its derivative vanishes.
- [Integration by parts for two whole-line Sobolev functions](../../../../../distributions/distributional-derivatives/weak-differentiation-on-the-real-line/integration-by-parts-for-two-whole-line-sobolev-functions.md), for the quadratic form of the extremal function.
- [Whole-line mollification in the Sobolev norm](../../../../../distributions/distributional-derivatives/weak-differentiation-on-the-real-line/whole-line-mollification-in-the-sobolev-norm.md), with $k=1$, for smooth approximations in $H^1(\mathbb R)$.
- [Smooth bump function centred at a point](../../../../../../Geometry/differential-geometry/differentiable-manifolds/smooth-bump-functions-and-partitions-of-unity/smooth-bump-function/smooth-bump-function-centred-at-a-point.md) and [A bump equals one near its centre](../../../../../../Geometry/differential-geometry/differentiable-manifolds/smooth-bump-functions-and-partitions-of-unity/smooth-bump-function/a-bump-equals-one-near-its-centre.md), on $M=E=\mathbb R$ with the identity chart, for a smooth compactly supported cutoff $\chi\in[0,1]$ equal to $1$ near $0$, and for the nonnegative bump normalised against $q'$.
- [Smooth separation of disjoint closed sets](../../../../../../Geometry/differential-geometry/differentiable-manifolds/smooth-bump-functions-and-partitions-of-unity/smooth-partition-of-unity/smooth-separation-of-disjoint-closed-sets.md): a smooth cutoff equal to $1$ on $[-1,1]$ and $0$ outside $(-2,2)$, so smooth with compact support.
- [Dominated convergence theorem along a countably generated filter](../../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md), for the $H^1$ convergence of the cut-off approximations $\chi(\cdot/R)\,v$.
- [Integrability of a decaying exponential on a half-line](../../../../../../Analysis/real-functions/integration/evaluations-of-definite-and-improper-integrals/improper-integrals/integrability-of-a-decaying-exponential-on-a-half-line.md), for integrability of $q'$, of the extremal function and of its derivatives, all bounded by multiples of $e^{-c|z|}$ with $c>0$.
- [Integral of an odd function over a symmetric interval](../../../../../../Analysis/complex-analysis/cauchy-theory/contour-integrals-over-rectangles/odd-integral-eq-zero.md), for $\int_{-T}^T\psi q'=0$ with $\psi$ odd and $q'$ even.
- [Cauchy–Schwarz inequality in an inner product space](../../../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md), for $\langle u,v\rangle\le\|u\|\|v\|$ in $L^2(\mathbb R)$.
- [Derivative of the hyperbolic tangent](../../../../../../Analysis/special-functions/elementary-transcendental-functions/inverse-hyperbolic-functions/has-deriv-at-tanh.md), [Derivative of the real hyperbolic cosine](../../../../../../Analysis/harmonic-analysis/fourier-series/convergence-of-fourier-series/dirichlet-problem-on-a-rectangle/derivative-of-real-hyperbolic-cosine.md) and [Derivative of the real hyperbolic sine](../../../../../../Analysis/harmonic-analysis/fourier-series/convergence-of-fourier-series/dirichlet-problem-on-a-rectangle/derivative-of-real-hyperbolic-sine.md), with the quotient rule, for the derivatives of $\operatorname{sech}$ and of the extremal function.
- [Derivative of a product of functions with values in a normed algebra](../../../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md), for the product rule.
- [Derivative of a pointwise reciprocal](../../../../../../Physics/physical-cosmology/binary-pulsar-timing/derivative-of-a-pointwise-reciprocal.md), for derivatives of $1/q'$, $1/q'^2$ and $\operatorname{sech}=1/\cosh$.
- [Chain rule for derivatives of functions of one variable over normed fields](../../../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md), for the substitution $y=z/\sqrt2$.
- The hyperbolic identities $\cosh^2-\sinh^2=1$, $1\pm\tanh y=e^{\pm y}\operatorname{sech}y$, $\cosh y\le e^{|y|}$ and $e^{|y|}\operatorname{sech}y\le2$, from $\cosh y=(e^y+e^{-y})/2$ and $\sinh y=(e^y-e^{-y})/2$ (plain text; Mathlib, `Real.cosh_sq`, `Real.cosh_eq`, `Real.sinh_eq`, `Real.tanh_eq_sinh_div_cosh`).
- The convergence of $\int_0^z$ of an integrable function as $z\to\infty$ and as $z\to-\infty$ (plain text; Mathlib, `MeasureTheory.intervalIntegral_tendsto_integral_Ioi` and `MeasureTheory.intervalIntegral_tendsto_integral_Iic`).

## Expansion

- Formalize the statement.

## Sources

- ATLAS, [Ginzburg–Landau free energy and phase-field gradient flows](ginzburg-landau-free-energy-and-phase-field-flows.md), for the definitions only. The main result is derived here.
