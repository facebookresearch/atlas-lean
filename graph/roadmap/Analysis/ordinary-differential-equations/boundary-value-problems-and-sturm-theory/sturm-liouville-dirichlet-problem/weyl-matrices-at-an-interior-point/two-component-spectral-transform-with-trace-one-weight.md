# Two-component spectral transform with trace-one weight

Write $v(\lambda,x)=(c(\lambda,x),s(\lambda,x))^{\mathsf T}$ for the real-energy solution column at the interior base point. There exist a positive Borel measure $\mu$ on $\mathbb R$ and a measurable positive semidefinite matrix $R(\lambda)$ of trace one for $\mu$-almost every $\lambda$ such that

$$(Uf)(\lambda)=\int_a^b v(\lambda,x)f(x)r(x)\,dx$$

is a unitary spectral transform onto the matrix-weighted $L^2$ space and sends the operator to multiplication by $\lambda$. Its target uses the inner product $\int F(\lambda)^*R(\lambda)G(\lambda)\,d\mu(\lambda)$, identifying vectors of zero seminorm. The forward integral is the target-space norm limit of integrations over compact intervals exhausting $(a,b)$.

## Depends on

- [Opposite-end Weyl coefficients at an interior point](opposite-end-weyl-coefficients-at-an-interior-point.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Measure](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)
- [Positive operator on a real or complex inner product space](../../../../operator-theory/bounded-operators/positive-operator-hilbert.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Integrating against a Radon–Nikodym derivative](../../../../../MeasureTheory/absolute-continuity-densities/radon-nikodym-theorem/lintegral-rn-deriv-mul.md): express both scalar channel measures as densities relative to their sum before changing the solution basis.

## Expansion

Attach the two-channel spectral mapping and measurable change of basis in Lemma 9.13 and the proof of Lemma 9.28, pp. 232–233, 245–246.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=257), 2nd ed., AMS Graduate Studies in Mathematics 157, §9.6, Lemma 9.28, (9.97)–(9.101), pp. 245–246, including the norm-limit convention following (9.99); the intertwining verification is posed as an exercise in the closing paragraph of that proof, p. 246; the spectral mapping itself is stated in the lemma.
