# Conditional expectation commutes with real or complex scalars

Let \(K\) be an \(\mathrm{RCLike}\) field, \(E\) a real Banach space also carrying a normed \(K\)-space structure, and \(\mu\) a measure. For any \(c\in K\), any \(f:\Omega\to E\), and any conditioning \(\sigma\)-algebra \(\mathcal A_0\), \(\mathbb E_\mu[c\cdot f\mid\mathcal A_0]=c\cdot\mathbb E_\mu[f\mid\mathcal A_0]\) \(\mu\)-almost everywhere, with the zero convention for invalid conditioning or nonintegrable inputs.

## Sources

- The mathlib Community, *mathlib4* at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MeasureTheory.condExp_smul](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/ConditionalExpectation/Basic.lean#L314).
