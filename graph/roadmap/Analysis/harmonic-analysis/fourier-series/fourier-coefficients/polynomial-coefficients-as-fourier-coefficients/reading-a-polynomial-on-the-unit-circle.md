# Reading a polynomial on the unit circle

Let $p$ be a complex polynomial. For every natural number $n$, the Fourier coefficient at frequency $n$ of the $2\pi$-periodic function $\theta\mapsto p(e^{i\theta})$ equals the coefficient of $X^n$ in $p$. The coefficient uses the normalized angular integral, with the factor $e^{-in\theta}$ in the integrand and normalization $1/(2\pi)$. No assertion about negative frequencies belongs to this natural-frequency lemma.

Source: Mathlib, [`Polynomial.fourierCoeff_toAddCircle_natCast`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Polynomial/Fourier.lean#L81 "Polynomial.fourierCoeff_toAddCircle_natCast").
