# Pool Filter

The forward recursion for pool size $N$, switch parameter $r$, depths $d$ and observed
fractions $y$. The mean is stored relative to $1/2$. Start at centred mean zero and variance
$1/(4N)$. At block $i+1$ use array index $i$. Predict with slope $1-2r$ and process variance
$r(1-r)/N$. For positive depth update with $y_i-1/2$ and variance $1/(4d_i)$; otherwise keep
the prediction. All real inputs are allowed algebraically, with zero inverse at zero.
