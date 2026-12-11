# Program (P1) bound from normalized equal-revenue price feasibility

For `n` buyers with
concave continuous curves `r i` on `[0, 1]` satisfying `r i 0 ≥ 0` and `r i 1 ≥ 0`, if `p * (1 -
(p / (p + 1)) * ∏ i, (1 - sellQuantile (r i) p)) ≤ 1` for every `p > 1`, then `2 + ∫ x in Ioi 1,
(1 - ∏ i, virtualCDF (r i) x) ≤ cStar`.

## Sources

- Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, Proc. 51st STOC (2019), pp. 674–685; arXiv:1811.00763v1, §3.1 (constraint (C0) and its relaxation (C2)) and §5.1 (the upper-bound part of Theorem 1, for regular distributions); the statement for concave continuous curves with nonnegative endpoints is derived here.
