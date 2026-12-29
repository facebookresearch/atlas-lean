# Filter Step eq

For pool size $N$, switch parameter $r$, depth $d$ and observation $y$, the scalar
prediction has mean $m'=(1-2r)m+r$ and variance $P=(1-2r)^2 V+r(1-r)/N$, where $m$ and $V$
are the input mean and variance. With both means and observations centred at $1/2$, the Kalman
step gives mean $m'+K(y-m')$ in original units and variance $(1-K)P$. The gain is
$K=P/(P+1/(4d))$ for positive depth. At depth zero the prediction alone gives this formula
with $K=0$. These are algebraic identities with division by zero interpreted as zero.
