# False discovery rate of Benjamini–Hochberg with fixed unnormalised weights

Let $P$ be a measurable vector of $m$ p-values in $[0,1]$ on a probability space. Assume
threshold PRDS on the null set $H_0$ and $\Pr(P_i\le t)\le t$ for each null $i$ and
$t\in[0,1]$. Threshold PRDS means that for each null $i$ and measurable increasing set $D$,
$\Pr(P\in D\mid P_i\le t)$ is nondecreasing in $t$ wherever defined. Fix weights
$w_i\in[0,\infty]$ finite on $H_0$. For $0\le q<1$, applying
Benjamini–Hochberg to the clipped quotients $\min(P_i/w_i,1)$ gives expected false discovery
proportion at most $\sum_{i\in H_0} q w_i/m$. A positive p-value divided by zero clips to one;
$0/0=0$ and division by infinity gives zero. The proportion is the fraction of rejections
that are null, or zero for no rejections. For an empty family the bound is zero.

## Sources

- [N. Ignatiadis, R. Wang and A. Ramdas, *E-values as unnormalized weights in multiple testing* (Theorems 4.3 and 4.7) (not read; unverified)](<https://doi.org/10.1093/biomet/asad057>).
