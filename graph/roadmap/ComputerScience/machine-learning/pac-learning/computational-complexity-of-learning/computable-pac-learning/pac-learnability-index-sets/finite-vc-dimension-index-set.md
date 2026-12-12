# The finite VC dimension index set is Σ⁰₂

Let $(\mathcal H_j)_{j\in\mathbb N}$ be a computable family of nonempty classes of binary hypotheses on $\mathbb N$. The set

$$
\{j\in\mathbb N:\operatorname{VCdim}(\mathcal H_j)<\infty\}
$$

belongs to $\Sigma^0_2$. Finite VC dimension means that for some $d\in\mathbb N$ no set of $d$ distinct inputs is shattered: on each such set at least one binary labeling is missing from the restrictions of the hypotheses.

## Depends on

- [Computable families of binary hypothesis classes](computable-family.md)
- [Shattering a finite set by realizing all its traces](../../../sample-complexity-and-combinatorial-dimensions/finite-traces-of-a-concept-class/trace-family-eq-univ-iff.md)
- [The arithmetical class Σₙ](../../../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)

## Proof depends on

- [A fixed VC dimension bound is Π⁰₁](vc-dimension-below-a-bound.md)

## Sources

- Tom F. Sterkenburg, [“On characterizations of learnability with computable learners”](https://proceedings.mlr.press/v178/sterkenburg22a/sterkenburg22a.pdf), COLT 2022, PMLR 178, §4.2, paragraph following equation (3), immediately before Fact 3.
