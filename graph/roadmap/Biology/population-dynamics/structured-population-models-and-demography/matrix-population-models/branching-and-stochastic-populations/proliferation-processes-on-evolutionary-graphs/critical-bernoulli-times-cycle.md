# Time ratios on a cycle at critical Bernoulli proliferation

Consider the [Moran and Bernoulli processes](README.md) on the cycle $C_N$, $N\ge 3$, with mutant fitness $r>0$ and resident fitness $1$. Let $p_c$ be any real function of $r$ such that, for all sufficiently large $r$, $p_c(r)\in(0,1]$ is [critical](critical-proliferation.md): a single mutant placed uniformly at random has the same fixation probability under Bernoulli proliferation with parameter $p_c(r)$ as under the Moran rule.

Write $\rho^B$ and $P^B$ for the ratios (Moran over Bernoulli) of the mean times to absorption and to fixation, respectively. Average over the starting vertex of the single mutant, conditioning on fixation at each vertex for the fixation time. Then

$$\lim_{r\to\infty}\rho^B(r,p_c(r))=\lim_{r\to\infty}P^B(r,p_c(r))=\frac{2N(N-1)}{(N+1)(N-2)}.$$

## Sources

- F. Alcalde Cuesta, G. Guerberoff, Á. Lozano Rojo, "Absorption and fixation times for evolutionary processes on graphs", *Royal Society Open Science* 13(11) (2026), 260131, <https://doi.org/10.1098/rsos.260131> (preprint arXiv:2601.09737).
