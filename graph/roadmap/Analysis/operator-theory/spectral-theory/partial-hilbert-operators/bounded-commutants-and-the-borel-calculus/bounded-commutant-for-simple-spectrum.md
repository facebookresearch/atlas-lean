# Bounded commutant for simple spectrum

Let $A$ be self-adjoint on a nonzero separable complex Hilbert space and have simple spectrum: there is a vector $v$ whose cyclic subspace is the entire space, so the vectors $g(A)v$ for bounded Borel $g$ have dense span. A bounded operator $B$ commutes with $A$ in the resolvent sense if and only if there is a bounded complex Borel function $f$ on $\mathbb R$ such that $B=f(A)$.

## Depends on

- [Commutation with a conjugate resolvent pair](commutation-with-a-conjugate-resolvent-pair.md)
- [Spectral integration against a projection-valued measure](../../spectral-measures-and-integrals/spectral-integration-against-a-pvm.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [Borel σ-algebra](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Bounded Borel functions preserve commutation](bounded-borel-functions-preserve-commutation.md)
- [Measurable representatives of essentially bounded functions](../../../integral-and-multiplication/multiplication-operators-on-l/exists-measurable-mem-lp.md): in the cyclic model let $h=B1$. Testing $B\mathbf 1_E=\mathbf 1_Eh$ for Borel $E$ gives $|h|\le\|B\|$ almost everywhere; choose a Borel version and truncate on a null set to make it bounded everywhere.
- [Continuous maps into a Hausdorff space that agree on a dense set are equal](../../../../../Topology/general-topology/hausdorff-separation/continuous-maps-agree-on-dense.md): the multiplier and the given operator agree first on bounded Borel functions in the finite scalar measure space, then on their dense span.
- [Commutation of two bounded spectral integrals](../../spectral-measures-and-integrals/integral-representation/spectral-integral-commute.md): in the reverse direction the bounded spectral multiplier commutes with both resolvents, also bounded functions of the same spectral measure.

## Expansion

Attach the scalar cyclic multiplication representation for the possibly unbounded generator in the proof of Theorem 4.8, p. 137, with the domain correspondence of (3.36)–(3.38), pp. 105–106.

## Related topics

- [Changing the generator of a cyclic spectral model](../../spectral-theorem-for-bounded-self-adjoint-operat/changing-the-cyclic-generator.md): cyclic equivalence for a bounded generator rather than a characterization of its commutant.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=149), 2nd ed., AMS Graduate Studies in Mathematics 157, §4.2, Theorem 4.8 and proof, p. 137; §3.1, cyclic coordinates (3.35)–(3.38), pp. 105–106, and simple spectrum on p. 107.
