# Averaging the false discovery rate over independent weights

For measurable,
independent vectors $P\in[0,1]^m$ and $E\in[0,\infty]^m$ on a probability space, the
expected false discovery proportion of e-weighted Benjamini–Hochberg at any real level $q$
with null set $H_0$ equals the average over the law of $E$ of the fixed-weight rate for $P$.
The procedure applies Benjamini–Hochberg to $\min(P_i/E_i,1)$, with $0/0=0$, positive
values divided by zero clipped to one and division by infinity giving zero. The proportion
is the fraction of rejections that are null, or zero for no rejections. No independence
within either vector is required.

## Sources

- [N. Ignatiadis, R. Wang and A. Ramdas, *E-values as unnormalized weights in multiple testing* (Assumption 4.6 and Theorem 4.7) (not read; unverified)](<https://doi.org/10.1093/biomet/asad057>).
