# Uniform word rewriting termination reduces to some-branch standard chase termination

**Lemma.** There is a computable map taking a finite word rewriting system $R$ over a finite alphabet to a finite set $\Sigma_R$ of tuple-generating dependencies over a finite relational schema such that the following are equivalent:

- From every finite word over the alphabet, every derivation by $R$ is finite.
- For each finite instance over the output schema, some standard chase sequence with $\Sigma_R$ reaches a state with no active trigger.

The output dependencies may use constants. The instances may contain labelled nulls and need not encode words. The choice of sequence may depend on the instance.

## Depends on

- [Uniform termination of word rewriting](uniform-word-rewriting-termination.md)
- [Rewriting rules](../../../../TheoryOfComputation/undecidable-problems/string-rewriting-systems/rule.md)
- [One-step rewriting](../../../../TheoryOfComputation/undecidable-problems/string-rewriting-systems/step.md)
- [Chase variants and their termination classes](chase-variants-and-termination-classes.md)
- [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

None.

## Expansion

- The encoding of rewrite rules and words by dependencies and path instances (§5, pp. 242–243).
- The correspondence between derivations and chase results on encoded words (§5, Theorem 5.6 for the core chase and the transfer in Theorem 5.15).
- The treatment of arbitrary inputs, including the saturation rules for cyclic instances (§5, pp. 246–249).

## Sources

- Gösta Grahne and Adrian Onet, [*Anatomy of the Chase*](https://users.encs.concordia.ca/~grahne/papers/fundamenta-chase.pdf), Fundamenta Informaticae 157(3), 2018, §5, Definition 5.2, the construction on pp. 242–243 and 246, Theorem 5.13 and the proof sketch of Theorem 5.15, pp. 248–249.
