# Profile Log Likelihood

The profile log-likelihood of a hypothesis: the supremum of `ℓ A β Vg Ve` over all
fixed-effect matrices `A`, SNP effects `β`, positive semidefinite genetic covariances `Vg` and
positive definite residual covariances `Ve`; the null (`null = true`) additionally fixes `β = 0`.
When these values are bounded above this is a finite maximized log-likelihood (otherwise Lean's
`sSup` gives `0`); no existence or convergence of an optimizer is asserted.
