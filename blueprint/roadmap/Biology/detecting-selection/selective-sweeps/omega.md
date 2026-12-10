# Kim–Nielsen ω statistic of a split

For pairwise LD values `r2` on the `S` sites of a window
and a split `ℓ`, `omega r2 ℓ` is the mean of `r2` over the `C(ℓ, 2) + C(S − ℓ, 2)` same-side pairs
divided by its mean over the `ℓ (S − ℓ)` straddling pairs. A zero straddling sum makes the value `0`
by Lean's convention `x / 0 = 0` (`omega_eq_zero_of_acrossSum_eq_zero`). The statistic of a sample
`h` is `omega (rSq h) ℓ`.

## Sources

- Y. Kim and R. Nielsen, *Linkage disequilibrium as a signature of selective sweeps*, Genetics 167 (2004), 1513–1524, doi:10.1534/genetics.103.025387, section *Patterns of LD revealed by simple summary statistics*, equation (1).
