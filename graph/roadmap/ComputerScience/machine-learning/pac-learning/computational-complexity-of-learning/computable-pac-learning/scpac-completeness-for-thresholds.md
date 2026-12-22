# A computable threshold family with a Σ⁰₃-complete SCPAC index set

There exists a sequence $(\mathcal H_j)_{j\in\mathbb N}$ of nonempty classes of binary thresholds on $\mathbb N$, allowing the constant one function, such that a single algorithm given $j$ enumerates programs for exactly the members of $\mathcal H_j$ and the set

$$
I=\{j\in\mathbb N : \mathcal H_j\text{ is SCPAC learnable}\}
$$

is $\Sigma^0_3$-complete under [many-one reductions](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/Reduce.lean#L41 "ManyOneReducible"). That is, $I\in\Sigma^0_3$ and for each $A\subseteq\mathbb N$ in $\Sigma^0_3$ there is a total computable $f:\mathbb N\to\mathbb N$ with $n\in A$ exactly when $f(n)\in I$ for all $n\in\mathbb N$.

The finite thresholds label $x$ by one exactly for $x<i$, with cutoff $i\in\mathbb N$. SCPAC learning is proper and agnostic, with a total computable learner and a total computable sample size bound.

## Depends on

- [Enumerating a predicate](../../../../../TheoryOfComputation/computability/enumerators/enumerates.md)
- [SCPAC learnability](scpac-learnability.md)
- [The arithmetical class $\Sigma_n$](../../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)

## Proof depends on

- [Parametrized s-m-n theorem](../../../../../TheoryOfComputation/computability/exists-computable-code.md)
- [The SCPAC indices of the threshold family are exactly REC](threshold-scpac-index-set.md)
- [The index set of computable c.e. sets is Σ⁰₃-complete](../../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/recursiveness-index-set-is-sigma03-complete.md)

## Sources

- Tom F. Sterkenburg, [*On characterizations of learnability with computable learners*](https://proceedings.mlr.press/v178/sterkenburg22a/sterkenburg22a.pdf), COLT 2022, PMLR 178, §2.2, Definition 6; §4.1, first two paragraphs on PDF p. 9 (uniform enumeration); §4.2, Proposition 16 and its threshold construction, PDF p. 12.
