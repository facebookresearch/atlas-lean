# Agreeing and disagreeing reads of a pair

Under `blockLaw p c n b`, the numbers of reads
reporting parity `b` and parity `!b` are independent Poisson counts with means
`perPairRate c n · 2 (1 - θ)/2` and `perPairRate c n · 2 θ/2` (weights clipped at `0`).

## Sources

- G. M. Kamath, E. Şaşoğlu, D. Tse, *Optimal haplotype assembly from high-throughput mate-pair reads*, arXiv:1502.01975 (2015), Section III and Appendix A (Poisson races).
