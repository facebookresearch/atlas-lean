# Error term of one round

For naturals $L$ and $i$,
$s_L(i) = \sum_{j = 2^i}^{2^{i+1} - 1} \binom{2^{i+1} - 1}{j} / L^j$, with Lean's convention
$x / 0 = 0$ (so $s_0(i) = 0$; it is used for $L \ge 1$).
