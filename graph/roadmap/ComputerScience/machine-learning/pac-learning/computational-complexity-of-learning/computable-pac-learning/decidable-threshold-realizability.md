# Deciding threshold realizability is equivalent to deciding the cutoffs

Let $W_j$ be the domain of program $j$ in the standard numbering, for $j\in\mathbb N$. Take the constant one function and all binary thresholds on $\mathbb N$ with positive region $\{x:x<i\}$ for $i\in W_j$ as the class $\mathcal T_j$. Then

$$
B_{\mathcal T_j}\text{ is decidable}\quad\Longleftrightarrow\quad W_j\text{ is decidable}.
$$

Here $B_{\mathcal T_j}$ is the set of codes of finite labeled sequences on which some member of $\mathcal T_j$ agrees with every label, for any fixed computable bijection between samples and natural numbers.

## Depends on

- [Threshold classes indexed by computably enumerable sets](thresholds-from-enumerable-sets.md)
- [Codes of realizable binary samples](realizable-sample-codes.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Searching a computable list with a computable test is computable](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/computable-list-any.md)

## Sources

- Tom F. Sterkenburg, [*On characterizations of learnability with computable learners*](https://proceedings.mlr.press/v178/sterkenburg22a/sterkenburg22a.pdf), COLT 2022, PMLR 178, §4.2, proof of Proposition 16, PDF p. 12 (equivalence for the family with strict cutoffs).
