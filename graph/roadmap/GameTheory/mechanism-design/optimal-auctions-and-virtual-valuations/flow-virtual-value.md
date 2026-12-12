# Virtual value of a flow

For values $v$, weights $f$ and a flow $\lambda$ on a finite
set $T$ of types, the virtual value of type $t$ for item $j$ is
$\Phi(t, j) = v(t, j) - \frac{1}{f(t)} \sum_{s \in T} \lambda(s, t)\,(v(s, j) - v(t, j))$,
with $1/0$ read as $0$.

## Sources

- introduced here, for the virtual value functions of Y. Cai, N. R. Devanur and S. M. Weinberg, STOC 2016; SIAM J. Comput. 50(3) (2021), numbering of arXiv:1812.01577v1 (the version read): §3, Definition 5, which are stated there for a flow and the positive probabilities $f_i(t_i)$ of the finitely many value-vector types of independent unit-demand or additive bidders.
