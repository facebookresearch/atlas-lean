# A computable family with a Σ⁰₂-complete PAC learnability index set

There is a computable family $(\mathcal H_j)_{j\in\mathbb N}$ of nonempty classes of total computable functions $\mathbb N\to\{0,1\}$ for which the index set

$$
I=\{j\in\mathbb N:\mathcal H_j\text{ is properly agnostically PAC learnable}\}
$$

is $\Sigma^0_2$-complete under [many-one reductions](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/Reduce.lean#L41 "ManyOneReducible"). That is, $I\in\Sigma^0_2$, and for every $B\subseteq\mathbb N$ in $\Sigma^0_2$ there exists a total computable $f:\mathbb N\to\mathbb N$ such that $n\in B$ if and only if $f(n)\in I$ for all $n$. The learners themselves need not be computable.

## Depends on

- [Computable families of binary hypothesis classes](computable-family.md)
- [Learners and agnostic PAC learnability](../../../agnostic-pac-learning-and-uniform-convergence/learners-and-agnostic-pac-learnability.md)
- [The arithmetical class Σₙ](../../../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)

## Proof depends on

- [The witness class has finite VC dimension exactly at FIN](finite-vc-dimension-in-the-witness-family.md)
- [Fundamental theorem of statistical learning for binary classification](../../../../generalization-bounds-and-concentration/vc-and-natarajan-classes/fundamental-theorem-of-statistical-learning.md)
- [Many-one completeness of FIN for Σ⁰₂](../../../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/totality-and-finiteness-index-sets-are-complete.md)

## Sources

- Tom F. Sterkenburg, [“On characterizations of learnability with computable learners”](https://proceedings.mlr.press/v178/sterkenburg22a/sterkenburg22a.pdf), COLT 2022, PMLR 178, §4.2, Proposition 13 (attributed to Schaefer) and its proof.
