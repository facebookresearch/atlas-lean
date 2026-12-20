# The PAC learnability index set is Σ⁰₂

For every computable family $(\mathcal H_j)_{j\in\mathbb N}$ of nonempty classes of total computable hypotheses $\mathbb N\to\{0,1\}$, the index set

$$
\{j\in\mathbb N:\mathcal H_j\text{ is PAC learnable}\}
$$

belongs to $\Sigma^0_2$. Learnability is proper and agnostic for binary 0–1 loss: the learner outputs a member of its class, and the guarantee ranges over all distributions on labeled examples. Neither the learner nor its sample-size bound is required to be computable.

## Depends on

- [Computable families of binary hypothesis classes](computable-family.md)
- [Learners and agnostic PAC learnability](../../../agnostic-pac-learning-and-uniform-convergence/learners-and-agnostic-pac-learnability.md)
- [The arithmetical class Σₙ](../../../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)

## Proof depends on

- [The finite VC dimension index set is Σ⁰₂](finite-vc-dimension-index-set.md)
- [Fundamental theorem of statistical learning for binary classification](../../../../generalization-bounds-and-concentration/vc-and-natarajan-classes/fundamental-theorem-of-statistical-learning.md)

## Sources

- Tom F. Sterkenburg, [“On characterizations of learnability with computable learners”](https://proceedings.mlr.press/v178/sterkenburg22a/sterkenburg22a.pdf), COLT 2022, PMLR 178, §2.1, Definition 1 and Theorem 4, and §4.2, Fact 3.
