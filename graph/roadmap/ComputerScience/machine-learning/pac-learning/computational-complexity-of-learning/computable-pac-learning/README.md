# Computable PAC learning

PAC learning with computable hypotheses and computable learners, and how hard it is to decide learnability for effectively given families of hypothesis classes.

- [SCPAC learnability](scpac-learnability.md)
- [PAC learnability is Σ⁰₂-complete for a computable family](pac-learnability-is-sigma2-complete.md)
- [Finiteness of complexity measures of computable function classes is undecidable](finiteness-of-learning-dimensions-is-undecidable.md)

## The SCPAC upper bound

- [Computable empirical risk minimization](computable-erm.md)
- [Characterization of proper SCPAC learnability](scpac-characterization.md)
- [Codes of realizable binary samples](realizable-sample-codes.md)
- [Computable ERM is equivalent to decidable sample realizability](computable-erm-iff-decidable-realizability.md)
- [Decidability of sample realizability is a Σ⁰₃ condition](decidable-realizability-index-set.md)
- [The SCPAC learnability index set is Σ⁰₃](scpac-learnability-upper-bound.md)

## A threshold family attaining the bound

Even for these classes, no algorithm decides SCPAC learnability from the index. See [Sterkenburg, COLT 2022, §4.2, Proposition 16](https://proceedings.mlr.press/v178/sterkenburg22a/sterkenburg22a.pdf).

- [Threshold classes indexed by computably enumerable sets](thresholds-from-enumerable-sets.md)
- [The indexed threshold classes have finite VC dimension](finite-vc-dimension-of-threshold-classes.md)
- [Deciding threshold realizability is equivalent to deciding the cutoffs](decidable-threshold-realizability.md)
- [The SCPAC indices of the threshold family are exactly REC](threshold-scpac-index-set.md)
- [A computable threshold family with a Σ⁰₃-complete SCPAC index set](scpac-completeness-for-thresholds.md)
- [Computable family of binary hypothesis classes](computable-family-of-binary-hypothesis-classes.md) — defines uniform enumeration of codes for nonempty classes.
- [Finite-stage normal form for PAC learnability](finite-stage-normal-form-for-pac-learnability.md) — expresses learnability as a bound on the sizes of witnessed shattered sets.
- [Finite c.e. sets encode PAC learnability](finite-ce-sets-encode-pac-learnability.md) — constructs a family that is learnable exactly at the indices of finite sets.
