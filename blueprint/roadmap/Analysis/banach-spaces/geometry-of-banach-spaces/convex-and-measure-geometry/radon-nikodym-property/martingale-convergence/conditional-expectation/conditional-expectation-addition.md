# Conditional expectation preserves addition of integrable functions

Let \(E\) be a real Banach space, \(\mu\) a measure, and \(f,g\) Bochner integrable with respect to \(\mu\). For any \(\sigma\)-algebra \(\mathcal A_0\) on the same underlying space, \(\mathbb E_\mu[f+g\mid\mathcal A_0]=\mathbb E_\mu[f\mid\mathcal A_0]+\mathbb E_\mu[g\mid\mathcal A_0]\) \(\mu\)-almost everywhere, with the zero convention when the conditioning \(\sigma\)-algebra is not a subalgebra or its trimmed measure is not \(\sigma\)-finite.

## Sources

- The mathlib Community, *mathlib4* at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MeasureTheory.condExp_add](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/ConditionalExpectation/Basic.lean#L291).
