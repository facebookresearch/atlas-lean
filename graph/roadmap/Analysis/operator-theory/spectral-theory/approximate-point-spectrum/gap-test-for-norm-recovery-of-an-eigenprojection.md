# A gap test for norm recovery of an eigenspace projection

Let $A$ be a possibly unbounded self-adjoint operator on a separable complex Hilbert space and $a\in\mathbb R$. Write $P_a$ for its orthogonal spectral projection onto $\ker(A-aI)$, including the zero projection if $a$ is not an eigenvalue. Let $d=\inf\{|t-a|:t\in\sigma(A),\ t\ne a\}$, taking the infimum of the empty set to be $+\infty$. For every $\varepsilon>0$ one has the exact operator-norm error

$$
\left\|-i\varepsilon\bigl(A-(a+i\varepsilon)I\bigr)^{-1}-P_a\right\|=\frac{\varepsilon}{\sqrt{d^2+\varepsilon^2}},
$$

where the right side is zero for $d=+\infty$. Thus convergence to $P_a$ is in operator norm exactly when $a$ is not an accumulation point of $\sigma(A)$. At an accumulation point the error is one for **every** positive $\varepsilon$, although convergence on each fixed vector still holds. This applies to an embedded eigenvalue as well as to a point with no eigenvector.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../densely-defined-hilbert-operators-and-adjoints.md)
- [Separable space](../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Spectrum and eigenvalues of a closed operator](../../eigenvalue-inequalities/trial-space-estimates-for-self-adjoint-operators/spectrum-and-eigenvalues-of-a-closed-operator.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- [Projection-valued measures on a Hilbert space](../spectral-measures-and-integrals/projection-valued-measures.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)

## Proof depends on

- [Multiplication representation of a self-adjoint operator on a separable Hilbert space](../spectral-measures-and-integrals/separable-unbounded-spectral-multiplication.md)
- [Essential range](../../integral-and-multiplication/multiplication-operators-on-l/essential-range.md)
- [Norm of an L² multiplication operator with measurable multiplier](../../integral-and-multiplication/multiplication-operators-on-l/norm-lp-mul-clm-of-measurable.md)
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Expansion

A good expansion links:

- the [multiplication representation of a self-adjoint operator on a separable Hilbert space](../spectral-measures-and-integrals/separable-unbounded-spectral-multiplication.md);
- the spectrum of a multiplication operator by a real measurable $h$ equals the [essential range](../../integral-and-multiplication/multiplication-operators-on-l/essential-range.md) of $h$, and $h$ takes values in its essential range almost everywhere;
- the resolvent and the eigenspace projection $P_a$ in the model, as multiplication by $1/(h-z)$ and by the indicator of $\{h=a\}$;
- the [norm of an L² multiplication operator with measurable multiplier](../../integral-and-multiplication/multiplication-operators-on-l/norm-lp-mul-clm-of-measurable.md);
- the error multiplier, of modulus $\varepsilon/\sqrt{(h-a)^2+\varepsilon^2}$ off $\{h=a\}$ and $0$ on it;
- convergence on each fixed vector by [dominated convergence along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=144), AMS Graduate Studies in Mathematics 157 (2014), §4.1, printed p. 132, for the spectral projection of a single point. The main result is derived here.
