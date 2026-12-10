# Total cost through the augmented forward pass

For every $n$, the final readout after $n$
augmented layers, started from the lifted input $(x, b(x))$, equals
$b(x) + \sum_{k\lt n} \ell_k(x_k) + \ell_N(x_n)$, where $x_0 = x$, $x_{k+1} = M_k(x_k)$ is the physical
trajectory.
