# Positive regression dependence given p-value thresholds

Given a measure $\mu$,
a vector $P$ taking values in $[0,1]^m$ and a set $H_0$ of null indices, require for each
$i\in H_0$ and measurable increasing subset $D$ of the cube that the ratio
$\mu(P\in D,P_i\le t)/\mu(P_i\le t)$ be nondecreasing in the real threshold $t$.
Use real masses (infinite mass converts to zero) and zero for a zero denominator.
For measurable $P$ on a probability space this is monotonicity of the conditional
probability given $P_i\le t$ wherever defined. The condition is vacuous for empty $H_0$.

## Sources

- [N. Ignatiadis, R. Wang and A. Ramdas, *E-values as unnormalized weights in multiple testing* (Definitions 2.2, 2.4 and 2.9; Assumption 4.6) (not read; unverified)](<https://doi.org/10.1093/biomet/asad057>).
