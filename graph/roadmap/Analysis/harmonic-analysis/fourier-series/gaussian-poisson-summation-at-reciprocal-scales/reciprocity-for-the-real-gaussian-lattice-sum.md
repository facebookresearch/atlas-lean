# Reciprocity for the real Gaussian lattice sum

For every real $a>0$, $\sum_{n\in\mathbb Z}e^{-\pi a n^2}=a^{-1/2}\sum_{n\in\mathbb Z}e^{-\pi n^2/a}$. The index $n$ runs through **all** integers in each sum; $e^t$ denotes the ordinary real exponential and $a^{-1/2}=1/\sqrt a$. The statement is the identity of the two sums, not a general Poisson summation formula.

Source: Mathlib, [`Real.tsum_exp_neg_mul_int_sq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Gaussian/PoissonSummation.lean#L120 "Real.tsum_exp_neg_mul_int_sq").
