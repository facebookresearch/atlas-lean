# Qualitative reachability under definable cycle resets

Fix an o-minimal expansion of the ordered additive group of the reals with decidable first-order theory. Here o-minimality means that definable subsets of the line are finite unions of points and open intervals, possibly unbounded. Take a cycle-reset stochastic hybrid system on $L\times\mathbb R^n$ whose evolution maps, invariants, guards and reset relations are definable without parameters. Take a measurable target $B$ definable without parameters, location by location.

Assume the following equivalences, where equivalent measures have the same null sets. All the indicated definable supports are given without parameters.

- At every state $s$ the delay law is equivalent to the uniform law on the allowed delays $D(s)$ when this set is finite, and to Lebesgue measure restricted to $D(s)$ otherwise.
- The initial law $\mu$ is equivalent either to counting measure on a finite definable support or to Lebesgue measure on a definable support, with volume measured on the location slices.
- For each edge $e$ and valuation $v$, the set $R_e(v)$ is finite or has positive Lebesgue measure. Its reset law is equivalent respectively to counting measure or to Lebesgue measure restricted to that set.

Then it is decidable whether $r_\mu(B)=1$ and whether $r_\mu(B)=0$. The ordered field of reals $(\mathbb R,<,+,\cdot,0,1)$ is an example of the underlying structure.

## Depends on

- [Strong resets on simple cycles](strong-resets-on-simple-cycles.md)
- [Reachability tests for a stochastic hybrid system](reachability-tests-for-a-stochastic-hybrid-system.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Mixed steps of a stochastic hybrid system](mixed-steps-of-a-stochastic-hybrid-system.md)
- [Lebesgue measure on the real line](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [Counting measure of a measurable set](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/counting-measure.md)

## Proof depends on

- [Decisiveness under cycle resets](decisiveness-under-cycle-resets.md)
- [A sound finite abstraction under cycle resets](a-sound-finite-abstraction-under-cycle-resets.md)

## Expansion

Make the positive-probability predecessor test effective from the defining formulas. Then record effective construction of the finite abstraction, identification of the initial cells of positive mass and transfer of both qualitative tests.

## Sources

- P. Bouyer, T. Brihaye, M. Randour, C. Rivière and P. Vandenhove, [*Decisiveness of Stochastic Systems and its Application to Hybrid Models*](https://arxiv.org/abs/2001.04347v2), GandALF 2020, EPTCS 326, notation on p. 151, §3.3, Definitions 3.12–3.13, pp. 160–161 (definability and the ordered field), assumption $(\dagger)$ and Proposition 3.15 with its example, p. 161 (hypotheses and conclusion).
