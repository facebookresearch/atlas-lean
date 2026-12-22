# The SCPAC learnability index set is Σ⁰₃

Suppose $(\mathcal H_j)_{j\in\mathbb N}$ is a computable family of nonempty classes of total computable functions $\mathbb N\to\{0,1\}$: one algorithm takes $j$ and enumerates programs representing exactly $\mathcal H_j$. Then

$$
\{j\in\mathbb N : \mathcal H_j\text{ is SCPAC learnable}\}\in\Sigma^0_3.
$$

Learning is proper and agnostic for 0-1 loss. For each qualifying index there must be a total computable learner returning members of its class and a total computable sample size bound. Neither has to be uniform in the index.

## Depends on

- [Enumerating a predicate](../../../../../TheoryOfComputation/computability/enumerators/enumerates.md)
- [SCPAC learnability](scpac-learnability.md)
- [The arithmetical class $\Sigma_n$](../../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)

## Proof depends on

- [Characterization of proper SCPAC learnability](scpac-characterization.md)
- [PAC learnability is Σ⁰₂-complete for a computable family](pac-learnability-is-sigma2-complete.md)
- [Computable ERM is equivalent to decidable sample realizability](computable-erm-iff-decidable-realizability.md)
- [Decidability of sample realizability is a Σ⁰₃ condition](decidable-realizability-index-set.md)
- [Every Σₙ predicate is Σₙ₊₁](../../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/sigma-mono.md)

## Sources

- Tom F. Sterkenburg, [*On characterizations of learnability with computable learners*](https://proceedings.mlr.press/v178/sterkenburg22a/sterkenburg22a.pdf), COLT 2022, PMLR 178, §2.2, Definition 6; §4.1, computable families; §4.2, Proposition 15.
