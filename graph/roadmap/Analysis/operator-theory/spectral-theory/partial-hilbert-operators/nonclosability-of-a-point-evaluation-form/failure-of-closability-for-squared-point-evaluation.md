# Failure of closability for squared point evaluation

Use the separable complex Hilbert space $H=L^2((0,1),dx;\mathbb C)$ with inner product $\langle f,g\rangle=\int_0^1\overline{f(x)}g(x)\,dx$. Here the separability criterion of Lemma 0.37 applies with exponent two, the second-countable space $(0,1)$ and its outer regular Borel Lebesgue measure.

Let $V\subset H$ consist of the classes with a continuous representative on $[0,1]$. For $c\in[0,1]$ set $q_c(f)=|f(c)|^2$ on $V$, using that representative even at the endpoints.

For every such $c$, the nonnegative quadratic form $q_c$ is not closable in $H$. With the form norm

$$
\|f\|_{q_c}^2=\|f\|_2^2+q_c(f),
$$

closability would mean that every sequence in $V$ which is Cauchy in this norm and tends to zero in $H$ also tends to zero in the form norm.

## Depends on

- [Hilbert space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Separable space](../../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Point-evaluation form on continuous representatives](point-evaluation-form-on-continuous-representatives.md)
- [Closability and closure of a semibounded quadratic form](../quadratic-forms-and-friedrichs-extension/closure-of-a-semibounded-form.md)
- [Shifted norm of a semibounded Hermitian form](../quadratic-forms-and-friedrichs-extension/shifted-norm-of-a-semibounded-form.md)
- [Complete uniform space](../../../../../Topology/uniform-spaces/complete-space.md)

## Proof depends on

- [Completeness of $L^p$](../../../../../MeasureTheory/lp-spaces/completeness-of-lp-spaces/inst-complete-space.md)
- [Second-countable topological space](../../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/second-countable-topological-space.md): the interval has a countable basis of intervals with rational endpoints.
- [Regularity of locally finite measures on σ-compact pseudometrizable spaces](../../../../../MeasureTheory/measures/regular-measures/outer-regularity-of-lebesgue-measure/of-sigma-compact-space-of-is-locally-finite-measure.md): outer regularity of Lebesgue measure on the open unit interval.
- [Well-defined evaluation on the continuous domain](well-defined-evaluation-on-the-continuous-domain.md)
- [Shrinking tents in the two norms](shrinking-tents-in-the-two-norms.md)

## Related topics

- [Closable symmetric form](../../../../../Probability/markov-chains/dirichlet-forms/is-closable.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., AMS GSM 157 (2014), §0.6, Theorem 0.34, p. 33 (completeness), and Lemma 0.37, pp. 34–35 (separability for the second-countable interval with outer regular Borel measure); §1.1, (1.3), p. 43 (complex Hilbert space structure), and §1.2, p. 48 (separability convention); §2.3, p. 80 (form norm and sequential closability), and the point-evaluation example, pp. 80–81 (domain, range of $c$ and failure of closability).
