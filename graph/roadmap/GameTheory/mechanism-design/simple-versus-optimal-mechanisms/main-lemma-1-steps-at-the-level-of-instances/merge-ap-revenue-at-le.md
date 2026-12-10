# Instance-level AP feasibility for merging equal-revenue buyers (Step I of Main Lemma 1)

For nonnegative scales `b i ≥ 0` (`i : Fin m`), probability measures `ν j`, and any price `p >
0`, replacing the `m` buyers `equalRevenueLaw (b i)` by one buyer `equalRevenueLaw (∑ i, b i)`
satisfies `apRevenueAt (Fin.cons (equalRevenueLaw (∑ i, b i)) ν) p ≤ p * (1 - (∏ i, leftCDF
(equalRevenueLaw (b i)) p) * ∏ j, leftCDF (ν j) p)`.

## Sources

- Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, Proc. 51st STOC (2019), pp. 674–685; arXiv:1811.00763v1, §4.2 (Main Lemma 1, Step I: Special Buyer).
