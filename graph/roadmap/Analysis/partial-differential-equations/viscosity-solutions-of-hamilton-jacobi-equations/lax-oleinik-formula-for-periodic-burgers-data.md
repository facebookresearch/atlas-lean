# Lax–Oleinik formula for continuous periodic Burgers data

Let $L>0$, let $f:\mathbb R\to\mathbb R$ be continuous and $L$-periodic, hence bounded, and let $F(y)=\int_0^yf$. For $t>0$ and $x\in\mathbb R$ put

$$
\Phi_{x,t}(y)=F(y)+\frac{(x-y)^2}{2t} .
$$

1. For every $(x,t)$ the minimum of $\Phi_{x,t}$ over $\mathbb R$ is attained. If $x_1<x_2$, every minimizer for $(x_1,t)$ is at most every minimizer for $(x_2,t)$. For each $t>0$, all but countably many $x$ have exactly one minimizer $y(x,t)$.
2. Put $\tilde u(x,t)=(x-y(x,t))/t$ where the minimizer is unique, and $\tilde u(x,t)=0$ at the countably many other $x$. Then $\tilde u$ is $L$-periodic in $x$, $t\mapsto\tilde u(\cdot,t)$ is continuous into $L^1_{\rm loc}(\mathbb R)$ for $t>0$, and the Kružkov entropy solution $u$ of $u_t+(u^2/2)_x=0$ with $u(\cdot,0)=f$ equals $\tilde u$ almost everywhere. Time slices of $u$ are taken in this representative.

## Depends on

- [Kružkov entropy solution of a multidimensional scalar conservation law](../riemann-problem-for-hyperbolic-systems/scalar-conservation-laws-and-entropy-solutions/kruzkov-entropy-solution.md): the entropy solution.

## Proof depends on

- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../Topology/metric-spaces/heine-borel.md): closed bounded intervals are compact.
- [A continuous function attains its minimum on a nonempty compact set](../../../Topology/compactness/extreme-value-theorem/exists-is-min-on.md): a continuous function attains its minimum on a compact set.
- [Countable sets for measures vanishing on singletons](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/countable-null.md): countable sets are null.
- [Fundamental solution of the heat equation](../parabolic-equations/heat-equation/heat-kernel.md): the heat kernel and the heat equation for its convolutions.
- [Classical existence for the Burgers initial-value problem with bounded data](../viscous-dispersive-and-kinetic-evolution/viscous-burgers-equation-and-the-cole-hopf-trans/burgers-solution-solves-initial-value-of.md): the Cole–Hopf field solves viscous Burgers for $t>0$ and tends to $f$ pointwise as $t\to0^+$.
- [The Burgers solution as a weighted heat average of the initial velocity](../viscous-dispersive-and-kinetic-evolution/viscous-burgers-equation-and-the-cole-hopf-trans/burgers-solution-eq-weighted-heat.md): the field is a weighted heat average of $f$.
- [Uniform bounds are preserved by the constructed Burgers solution](../viscous-dispersive-and-kinetic-evolution/viscous-burgers-equation-and-the-cole-hopf-trans/abs-burgers-solution-le.md): the field is bounded by $\max|f|$.
- [Spatial derivative of the heat solution for exponentially growing data](../parabolic-equations/heat-equation/heat-evolution-for-exponentially-growing-data/heat-solution-has-deriv-at-space-of-exp.md): the spatial derivative of the heat convolution, giving the field as an average of $(x-y)/t$.
- [Global existence of Kružkov entropy solutions via vanishing viscosity](../riemann-problem-for-hyperbolic-systems/scalar-conservation-laws-and-entropy-solutions/existence-of-kruzkov-entropy-solutions-vanishing-viscosity.md): the viscous solutions converge to the entropy solution.
- [Kružkov L¹ contraction, comparison principle and uniqueness theorem](../riemann-problem-for-hyperbolic-systems/scalar-conservation-laws-and-entropy-solutions/kruzkov-l1-contraction-and-uniqueness.md): uniqueness of the entropy solution.
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): dominated convergence for real integrals, for the $L^1_{\rm loc}$ limits.
- [Product measure by horizontal sections](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-measure-horizontal.md): the measure of a product-measurable set is the integral of the measures of its sections, so a set with null time sections is null.

## Related topics

- [The Hopf–Lax formula](hopf-lax-is-viscosity-solution.md): the same action appears as the Hamilton–Jacobi value for a bounded Lipschitz initial potential.

## Expansion

- Formalize the statement, derived here.

## Sources

- Derived here. This is the classical Lax–Oleinik formula; the derivation here is independent.
