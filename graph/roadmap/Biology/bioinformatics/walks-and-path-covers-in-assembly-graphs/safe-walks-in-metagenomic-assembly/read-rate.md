# Mean number of reads

`readRate c n = c (n - 1) log n`, clipped at `0`.

## Sources

- G. M. Kamath, E. Şaşoğlu, D. Tse, *Optimal haplotype assembly from high-throughput mate-pair reads*, arXiv:1502.01975 (2015), Section III (`M ~ Poiss(c (n - 1) ln n)`).
