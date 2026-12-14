# Degree of a finite purely inseparable extension

Let $L/F$ be a finite purely inseparable field extension. Write $q$ for the exponential characteristic of $F$: it is $1$ in characteristic zero and the characteristic prime otherwise. There exists an integer $m\ge0$ such that $[L:F]=q^m$.

## Sources

- Keith Conrad, [*Separability*](https://kconrad.math.uconn.edu/blurbs/galoistheory/separable1.pdf), Corollary B.5, p. 15, for positive characteristic; the exponential-characteristic form includes characteristic zero.
- The Stacks Project, [pinned Fields source](https://github.com/stacks/stacks-project/blob/58aa52616ac4dd2abbe09658e4f090f126371076/fields.tex#L1580-L1593), [Tag 09HE](https://stacks.math.columbia.edu/tag/09HE), Definition 9.14.1, for the characteristic-zero convention.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsPurelyInseparable.finrank_eq_pow](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/PurelyInseparable/Basic.lean#L320 "IsPurelyInseparable.finrank_eq_pow").
