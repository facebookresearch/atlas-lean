# Accumulator of the augmented forward pass

Let $x_0 = x$ and $x_{k+1} = M_k(x_k)$. Starting
from the augmented state $(x, b(x))$, the accumulator after $n$ augmented layers is
$b(x) + \sum_{0 \le k < n} \ell_k(x_k)$.
