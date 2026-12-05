# The conditional expectation of the norm bounds the norm

Let \(E\) be a real Banach space, \(\mu\) a measure on \((\Omega,\mathcal A)\), and \(\mathcal A_0\) any \(\sigma\)-algebra on \(\Omega\). For any \(f:\Omega\to E\), \(\lVert\mathbb E_\mu[f\mid\mathcal A_0]\rVert\le\mathbb E_\mu[\lVert f\rVert\mid\mathcal A_0]\) \(\mu\)-almost everywhere. Each conditional expectation is zero if \(\mathcal A_0\not\subseteq\mathcal A\), the trimmed measure is not \(\sigma\)-finite, or its own input is not integrable.

## Sources

- The mathlib Community, *mathlib4* at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [norm_condExp_le](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/ConditionalExpectation/CondJensen.lean#L245).
