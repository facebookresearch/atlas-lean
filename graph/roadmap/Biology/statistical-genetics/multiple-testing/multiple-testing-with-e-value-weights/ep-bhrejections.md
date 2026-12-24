# Benjamini–Hochberg rejections with e-value weights

For $m$ p-values in $[0,1]$,
weights in $[0,\infty]$ and a real level $q$, apply Benjamini–Hochberg at level $q$ to
$\min(p_i/w_i,1)$ without normalising the weights. Here $0/0=0$, $p/0=\infty$ for $p>0$
and $p/\infty=0$. An empty family gives no rejections.

## Sources

- [N. Ignatiadis, R. Wang and A. Ramdas, *E-values as unnormalized weights in multiple testing* (Definition 4.2) (not read; unverified)](<https://doi.org/10.1093/biomet/asad057>).
