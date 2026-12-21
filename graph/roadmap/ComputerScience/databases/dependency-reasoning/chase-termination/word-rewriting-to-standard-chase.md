# Uniform word rewriting termination reduces to some-branch standard chase termination

**Lemma.** There is a computable map taking a finite word rewriting system $R$ over a finite alphabet to a finite set $\Sigma_R$ of tuple-generating dependencies over a finite relational schema such that the following are equivalent:

- From every finite word over the alphabet, every derivation by $R$ is finite.
- For each finite instance over the output schema, some standard chase sequence with $\Sigma_R$ reaches a state with no active trigger.

The output dependencies may use constants. The instances may contain labelled nulls and need not encode words. The choice of sequence may depend on the instance.

## Depends on

- [Uniform termination of word rewriting is Π⁰₂-complete](uniform-word-rewriting-termination.md)
- [Rewriting rules](../../../../TheoryOfComputation/undecidable-problems/string-rewriting-systems/rule.md)
- [One-step rewriting](../../../../TheoryOfComputation/undecidable-problems/string-rewriting-systems/step.md)
- [Chase variants and their termination classes](chase-variants-and-termination-classes.md)
- [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

None.

## Expansion

- Handle systems with an empty left-hand side separately by mapping them to a fixed set of dependencies for which some finite instance has no terminating standard chase branch.
- For rules with nonempty left-hand sides, give the encoding of rules and words by dependencies and path instances (§5, pp. 242–243).
- Relate derivations to chase results on encoded words (§5, Theorem 5.6 for the core chase).
- For acyclic instances, correct the path correspondence in Lemma 5.12 to cover constant vertices as well as labelled nulls (path definition, p. 243; Lemma 5.12, p. 248). Show how the corrected argument yields a terminating standard chase branch when the rewriting system terminates uniformly (Theorem 5.15, p. 249).
- For cyclic instances, account for the branch that first closes the instance under the active-domain, transitive-closure and saturation rules (§5, pp. 246–249).

## Sources

- Gösta Grahne and Adrian Onet, [*Anatomy of the Chase*](https://users.encs.concordia.ca/~grahne/papers/fundamenta-chase.pdf), Fundamenta Informaticae 157(3), 2018, §5, Definition 5.2, the construction on pp. 242–243 and 246, Theorem 5.13 and the proof sketch of Theorem 5.15, pp. 248–249.
