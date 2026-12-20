# A fixed VC dimension bound is Π⁰₁

Let $(\mathcal H_j)_{j\in\mathbb N}$ be a computable family of nonempty classes of binary hypotheses on $\mathbb N$. The relation on pairs $(j,d)$ of natural numbers given by

$$
\operatorname{VCdim}(\mathcal H_j)<d
$$

is $\Pi^0_1$: its complement is computably enumerable, uniformly in the class index and the bound. Here the inequality says that for every choice of $d$ distinct inputs there is a binary labeling of those inputs that no member of $\mathcal H_j$ realizes.

## Depends on

- [Computable families of binary hypothesis classes](computable-family.md)
- [Shattering a finite set by realizing all its traces](../../../sample-complexity-and-combinatorial-dimensions/finite-traces-of-a-concept-class/trace-family-eq-univ-iff.md)
- [The arithmetical class Πₙ](../../../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)

## Proof depends on

- [Bounded universal quantification preserves recursive enumerability](../../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/forall-mem.md)
- [Existential projection preserves recursive enumerability](../../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/exists.md)

## Sources

- Tom F. Sterkenburg, [“On characterizations of learnability with computable learners”](https://proceedings.mlr.press/v178/sterkenburg22a/sterkenburg22a.pdf), COLT 2022, PMLR 178, §2.1, Definition 3, and §4.2, equation (3) and the paragraph following it.
