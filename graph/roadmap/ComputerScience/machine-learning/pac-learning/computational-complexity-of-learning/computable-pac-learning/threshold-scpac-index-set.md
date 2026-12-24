# The SCPAC indices of the threshold family are exactly REC

Let $W_j$ be the domain of program $j$ in the standard numbering of partial computable functions on $\mathbb N$. Write $\mathcal T_j$ for the class consisting of the constant one function and the binary thresholds $x\mapsto\mathbf 1_{\{x<i\}}$ for $i\in W_j$. For proper agnostic learning with a computable learner and a computable sample size bound,

$$
\{j\in\mathbb N : \mathcal T_j\text{ is SCPAC learnable}\}
=\mathrm{REC}:=\{j\in\mathbb N : W_j\text{ is decidable}\}.
$$

## Depends on

- [Threshold classes indexed by computably enumerable sets](thresholds-from-enumerable-sets.md)
- [SCPAC learnability](scpac-learnability.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Recognizable languages are enumerable](../../../../../TheoryOfComputation/computability/enumerators/exists-enumerator.md)
- [Parametrized s-m-n theorem](../../../../../TheoryOfComputation/computability/exists-computable-code.md)
- [Characterization of proper SCPAC learnability](scpac-characterization.md)
- [Computable ERM is equivalent to decidable sample realizability](computable-erm-iff-decidable-realizability.md)
- [The indexed threshold classes have finite VC dimension](finite-vc-dimension-of-threshold-classes.md)
- [Deciding threshold realizability is equivalent to deciding the cutoffs](decidable-threshold-realizability.md)

## Sources

- Tom F. Sterkenburg, [*On characterizations of learnability with computable learners*](https://proceedings.mlr.press/v178/sterkenburg22a/sterkenburg22a.pdf), COLT 2022, PMLR 178, §2.2, Definition 6; §4.2, proof of Proposition 16, PDF p. 12, final equivalence.
