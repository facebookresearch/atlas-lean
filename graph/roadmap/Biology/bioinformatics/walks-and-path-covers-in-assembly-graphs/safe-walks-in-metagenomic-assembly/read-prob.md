# Probability of a read record

For the read `(i, a, b)`,
`readProb p S (i, a, b) = (n - 1)⁻¹ ∑_h (1/2) callProb p (S i ⊕ h) a · callProb p (S (i+1) ⊕ h) b`:
the pair is uniform, the homologue `h` is a fair coin (`h = true` reads the complement) and the
two calls err independently.

## Sources

- G. M. Kamath, E. Şaşoğlu, D. Tse, *Optimal haplotype assembly from high-throughput mate-pair reads*, arXiv:1502.01975 (2015), Section III.
