# A regular cut preserving a resolvent point

On $I=(a,b)$ take real coefficients $p^{-1},q,r\in L^1_{\rm loc}(I)$ with $p,r>0$ almost everywhere. Write $u^{[1]}=pu'$ and $\tau u=r^{-1}(-(u^{[1]})'+qu)$. Solutions and their quasi-derivatives are represented by locally absolutely continuous functions, and differential equations hold almost everywhere. Let $A$ be the real separated self-adjoint realization in $L^2(I,r\,dx)$. An endpoint solution means a nonzero solution of $(\tau-z)u=0$ square integrable near the specified end and satisfying its separated boundary condition if one is needed. In the limit-circle case the condition is $W_e(v,u)=0$, where $W_e$ is the one-sided limit of $v u^{[1]}-v^{[1]}u$ and $v$ is the fixed real boundary vector defining a nonzero functional on the maximal domain; at a limit-point end there is no additional trace condition.

Fix $z_0\in\rho(A)$ and $c\in(a,b)$. Keep either $(a,c)$ or $(c,b)$, retaining the original condition at the uncut end. One can choose a real separated condition at the new regular end $c$, either $u(c)=0$ or $u^{[1]}(c)=0$, so that $z_0$ belongs to the resolvent set of the resulting self-adjoint operator. The choice may depend on the retained side and on $z_0$.

## Depends on

- [Spectrum and eigenvalues of a closed operator](../../../../operator-theory/eigenvalue-inequalities/trial-space-estimates-for-self-adjoint-operators/spectrum-and-eigenvalues-of-a-closed-operator.md)
- [Absolutely continuous function on an interval](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Densely defined Hilbert operators and their adjoints](../../../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Sturm–Liouville expression with locally integrable coefficients](../boundary-data-for-sturm-liouville-operators/sturm-liouville-expression-with-locally-integrable-coefficients.md)
- [Maximal domain of the Sturm–Liouville expression](../boundary-data-for-sturm-liouville-operators/maximal-domain-in-the-weighted-square-integrable-space.md)
- [Regularity of a Sturm–Liouville endpoint](../boundary-data-for-sturm-liouville-operators/regularity-at-one-endpoint.md)
- [Endpoint Wronskians on the maximal domain](../boundary-data-for-sturm-liouville-operators/endpoint-wronskians-on-the-maximal-domain.md)

## Proof depends on

- [Canonical Green kernel from endpoint solutions](../../../../operator-theory/integral-and-multiplication/square-integrable-kernels/diagonal-green-kernel-tests/canonical-green-kernel-from-endpoint-solutions.md): use the separated self-adjoint realization and existence of the two independent endpoint solutions at a resolvent point, not any analytic choice of them.
- [Continuous traces at a regular Sturm–Liouville endpoint](../boundary-data-for-sturm-liouville-operators/continuous-traces-at-a-regular-endpoint.md)
- [A regular endpoint is limit circle](../boundary-data-for-sturm-liouville-operators/regular-endpoints-are-limit-circle.md)
- [Prescribing maximal-domain data at a regular endpoint](../boundary-data-for-sturm-liouville-operators/prescribing-data-at-a-regular-endpoint.md)
- [Wronskian at a regular Sturm–Liouville endpoint](../boundary-data-for-sturm-liouville-operators/wronskian-at-a-regular-endpoint.md)
- [Sturm–Liouville initial data at an interior point](../boundary-data-for-sturm-liouville-operators/initial-data-at-an-interior-point.md)
- [The Borel σ-algebra of a second-countable space is countably generated](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/countably-generated-borel-sigma-algebra.md)
- [σ-finite measure](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/sigma-finite.md): local integrability of $r$ gives σ-finiteness of $r\,dx$ on each interval.
- [Countable approximation in symmetric-difference mass](../../../../../MeasureTheory/measures/measures-and-countable-additivity/separable-measures/countable-approximation-in-symmetric-difference.md): separability of the measure.
- [Second-countable topological space](../../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/second-countable-topological-space.md): the topology of the weighted $L^2$ space has a countable base.
- [Separable space](../../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md): choosing a point from each nonempty basic open set gives a countable dense subset.
- Separability of the weighted $L^2$ spaces (Mathlib, `MeasureTheory.isSeparable_of_sigmaFinite`, `MeasureTheory.Lp.SecondCountableTopology`): exhaust each interval by compact subintervals of finite weighted measure.
- [Closedness of the adjoint, and the closure as the double adjoint](../../../../operator-theory/symmetric-and-closed-unbounded-operators/adjoint-is-closed-and-closure-is-double-adjoint.md): item 1, since the cut operator is self-adjoint.

## Expansion

Check the reduction to a regular endpoint in the cited proof. Choose the trace coordinate that does not vanish on a solution for the retained end, and impose its vanishing at the cut. To solve the inhomogeneous problem, extend the forcing by zero and apply the original resolvent. On the omitted side the result is a scalar multiple of a fixed endpoint solution. Bound the scalar by the norm on that side before correcting the retained solution by a homogeneous term. This proves bounded invertibility, not just absence of an eigenfunction.

## Sources

- Gerald Teschl, *Mathematical Methods in Quantum Mechanics*, 2nd ed., AMS Graduate Studies in Mathematics 157, §9.2, proof of Lemma 9.8, p. 226, for the reduction to a regular endpoint. The trace-coordinate argument is derived here.
- Mathlib, [separability of the measure](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/SeparableMeasure.lean#L348-L353) and [second countability of the function space](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/SeparableMeasure.lean#L423-L429).
