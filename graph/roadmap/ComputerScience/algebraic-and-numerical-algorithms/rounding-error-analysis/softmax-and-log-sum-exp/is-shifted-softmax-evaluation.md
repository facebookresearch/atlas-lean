# Is Shifted Softmax Evaluation

The data $x$, $k$, $u$ and $\hat g$ form a shifted-softmax evaluation when $\hat g$ is the
output of the two-pass shifted softmax with shift index $k$ under relative errors at most $u$: there
exist an order of the indices other than $k$ and errors $\delta\mathrm{sub}_i, \delta\mathrm{exp}_i,
\delta\mathrm{add}_i, \delta\mathrm{div}_i, \delta\mathrm{den}$ of absolute value at most $u$
such that, with $z_i = (x_i - x_k)(1 + \delta\mathrm{sub}_i)$ and
$w_i = \exp(z_i)(1 + \delta\mathrm{exp}_i)$, starting from $s = 0$ and updating
$s = (s + w_i)(1 + \delta\mathrm{add}_i)$ along that order, $d = (1 + s)(1 + \delta\mathrm{den})$
is computed once and $\hat g_i = (w_i / d)(1 + \delta\mathrm{div}_i)$ for every $i$.
The exponential at $k$ is rounded too, while the denominator uses the literal $1$. The
predicate allows any $k$ and any order; the rounding-error bound requires $k$ to be an index of
a maximal entry.

## Sources

- P. Blanchard, D. J. Higham and N. J. Higham, MIMS EPrint 2019.16, Algorithm 4.1, whose line 1 selects $a = x_k = \max_i x_i$ and whose lines 3–5 loop over `i = 1:n` and add the weight only for $i \ne k$; the predicate generalizes this to any $k$ and any order.
