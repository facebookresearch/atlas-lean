# Asymptotic spherical code rate

At real cutoff $s$, the rate is the real limsup over
natural $n\to\infty$ of $n^{-1}\log_2(M(n,s).\mathrm{toNat})$. The natural-number conversion
sends infinity to zero, `Real.logb` sends zero to zero, and the term at $n=0$ is zero by
Lean's convention for division by zero. This definition makes no assertion of convergence or
boundedness of the sequence at an arbitrary cutoff.

## Sources

- OpenAI, `ten-proofs`, `ComparatorChallenges/B_SphericalCodes.lean`, lines 239–244. https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/B_SphericalCodes.lean#L239-L244
