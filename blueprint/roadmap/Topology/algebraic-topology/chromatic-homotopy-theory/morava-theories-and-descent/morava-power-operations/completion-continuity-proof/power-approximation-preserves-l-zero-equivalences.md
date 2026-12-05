# Power approximation preserves derived-completion equivalences

For the fixed Honda Morava E-theory, the natural map L0T(N)→L0T(L0N) is an isomorphism for every graded E*-module N. Equivalently, T sends every map f with L0f an isomorphism to a map with L0T(f) an isomorphism.

## Proof sketch

For a free N compare N and L0N modulo m^k, where k is the continuity bound for each weight. The quotient comparison identifies these quotients. After applying residue tensor and T_m, the two vertical maps are isomorphisms by all-module residue continuity, hence the upper comparison is an isomorphism modulo m. T_m(L0N) is flat: flat completion and T-flatness provide this actual input. The residue-isomorphism lemma upgrades the comparison to an L0-isomorphism. The functors L0, inclusion of complete modules and T_m preserve reflexive coequalizers, so the result extends from free N to arbitrary N. Finally a coproduct of completion equivalences remains one after the left adjoint L0, giving the total T result.

## Depends on

- [morava weight approximation functor](../algebraic-approximation/morava-weight-approximation-functor.md)
- [l zero complete module reflection](../module-completion-and-freeness/l-zero-complete-module-reflection.md)

## Proof depends on

- [all module residue continuity](all-module-residue-continuity.md)
- [completion residue quotient comparison](completion-residue-quotient-comparison.md)
- [flat modules have pro free completion](flat-modules-have-pro-free-completion.md)
- [residue isomorphism flat target completion](residue-isomorphism-flat-target-completion.md)
- [weight approximation sifted colimits](../algebraic-approximation/weight-approximation-sifted-colimits.md)
- [algebraic approximation preserves flatness](../algebraic-approximation/algebraic-approximation-preserves-flatness.md)
- [complete module reflexive coequalizers](complete-module-reflexive-coequalizers.md)

## Sources

- Tobias Barthel and Martin Frankland, Completed power operations for Morava E-theory, Algebraic & Geometric Topology 15 (2015), 2065–2131, DOI 10.2140/agt.2015.15.2065. — [checked edition](https://msp.org/agt/2015/15-4/agt-v15-n4-p06-s.pdf), Theorem 3.19 p. 2082 = Theorem 4.3 and full proof p. 2086; completed-category reflexive coequalizers pp. 2120–2121.
