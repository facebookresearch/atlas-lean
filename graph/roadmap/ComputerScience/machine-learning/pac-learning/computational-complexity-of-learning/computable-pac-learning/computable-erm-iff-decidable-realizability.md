# Computable ERM is equivalent to decidable sample realizability

Let $\mathcal H$ be a nonempty class of total computable functions $\mathbb N\to\{0,1\}$ given by an enumeration of programs for its members. The enumeration is computable and its range represents exactly $\mathcal H$.

There is a total algorithm returning a member of $\mathcal H$ with the fewest mistakes on each finite labeled sample if and only if membership in $B_{\mathcal H}$ is decidable. Here $B_{\mathcal H}$ consists of the codes of samples on which some member makes no mistakes, using a fixed computable bijection between samples and natural numbers.

## Depends on

- [Enumerating a predicate](../../../../../TheoryOfComputation/computability/enumerators/enumerates.md)
- [Computable empirical risk minimization](computable-erm.md)
- [Codes of realizable binary samples](realizable-sample-codes.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [On a realizable sample, the 0-1 empirical risk minimizers are the version space](../../empirical-risk-minimization/is-erm-zero-one-loss-iff-mem-version-spa.md)
- [Searching a computable list with a computable test is computable](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/computable-list-any.md)
- [Selection for r.e. relations](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/exists-partrec-choose.md)

## Sources

- Tom F. Sterkenburg, [*On characterizations of learnability with computable learners*](https://proceedings.mlr.press/v178/sterkenburg22a/sterkenburg22a.pdf), COLT 2022, PMLR 178, §2.3, recursively enumerable representations; §4.2, Lemma 14 and the opening of the proof of Proposition 15.
