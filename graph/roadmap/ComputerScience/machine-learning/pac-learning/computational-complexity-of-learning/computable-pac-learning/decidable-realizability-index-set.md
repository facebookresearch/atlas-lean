# Decidability of sample realizability is a Σ⁰₃ condition

Let $(\mathcal H_j)_{j\in\mathbb N}$ be a family of classes of total computable functions $\mathbb N\to\{0,1\}$. A single algorithm on input $j$ enumerates programs representing exactly the members of $\mathcal H_j$. Fix a computable bijection from finite binary-labeled samples on $\mathbb N$ to $\mathbb N$, and write $B_{\mathcal H_j}$ for the codes of the samples realized without error by some member of $\mathcal H_j$. Then

$$
\{j\in\mathbb N : B_{\mathcal H_j}\text{ is decidable}\}\in\Sigma^0_3.
$$

The decision procedure may depend on $j$ and need not be obtained effectively from it.

## Depends on

- [Enumerating a predicate](../../../../../TheoryOfComputation/computability/enumerators/enumerates.md)
- [Codes of realizable binary samples](realizable-sample-codes.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [The arithmetical class $\Sigma_n$](../../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)

## Proof depends on

- [Existential projection preserves recursive enumerability](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/exists.md)
- [Post's theorem for multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable-iff-tm2-recognizable-and-t.md)

## Sources

- Tom F. Sterkenburg, [*On characterizations of learnability with computable learners*](https://proceedings.mlr.press/v178/sterkenburg22a/sterkenburg22a.pdf), COLT 2022, PMLR 178, §4.1, computable families; §4.2, proof of Proposition 15, PDF p. 12.
