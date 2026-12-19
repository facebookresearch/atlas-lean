# Testing equivalence of path chains on their traces

Let $\Gamma_1$ and $\Gamma_2$ be two chains in $U\subseteq\mathbb C$. Each is a finite integer combination of continuous paths $\gamma_i:[a_i,b_i]\to\mathbb C$ on compact intervals with $a_i<b_i$, with a finite partition of each interval into $C^1$ pieces whose velocities are nonzero up to the endpoints (one-sided there). Write $K$ for the union of the images of all paths in these presentations, including paths with zero coefficient. For a continuous complex-valued function on $K$, its integral on a chain is the signed sum of the path integrals, using the integer coefficients of the chain. More explicitly, if $\Gamma_r=\sum_{i\in I_r}c_i\gamma_i$ and the partition of the $i$th interval is $a_i=x_{i,0}<\cdots<x_{i,m_i}=b_i$, then
$\int_{\Gamma_r}f(z)\,dz=\sum_{i\in I_r}c_i\sum_{j=0}^{m_i-1}\int_{x_{i,j}}^{x_{i,j+1}}f(\gamma_i(t))\gamma'_{i,j}(t)\,dt$,
where $\gamma'_{i,j}$ is the derivative on that closed piece, one-sided at its endpoints. The same convention applies to functions on $U$ or $\mathbb C$.

The following three tests for equivalence of the chains agree: the integrals on $\Gamma_1$ and $\Gamma_2$ are equal for every continuous complex-valued function on $U$; they are equal for every such function on $\mathbb C$; and they are equal for every such function on $K$ with its subspace topology.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=59), v1.10 (November 5, 2026), §3.1, Definition 3.1.9, p. 58, and Remark 3.1.10, p. 59, for the equivalence tests; Definitions 3.1.1 and 3.1.3, pp. 52–53, for the path convention and the integral.
