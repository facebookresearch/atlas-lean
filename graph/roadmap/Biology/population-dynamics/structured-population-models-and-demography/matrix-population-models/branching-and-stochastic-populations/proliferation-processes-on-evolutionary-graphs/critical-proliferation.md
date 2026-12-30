# Critical proliferation and fixation probability

Let $G$ be a connected simple undirected graph on $N\ge 2$ vertices, with mutant fitness $r>0$ and resident fitness $1$. Start with a single mutant at a uniformly chosen vertex. Write $\Phi_1^M(r)$ for its probability of taking over the graph under the [birth-death Moran rule](README.md) and $\Phi_1^\beta(r,p)$ for that probability under Bernoulli ($\beta=B$) or binomial ($\beta=b$) proliferation with parameter $p$. Allow also $p=0$, when a reproducing mutant changes no vertex.

For each of the two proliferation rules there is a unique $p_c^\beta(r)\in(0,1]$ such that

$$\Phi_1^\beta(r,p_c^\beta(r))=\Phi_1^M(r).$$

For every $p\in[0,1]$, fixation is strictly more likely than under the Moran rule if $p>p_c^\beta(r)$ and strictly less likely if $p<p_c^\beta(r)$. When the critical value is $1$, there is no admissible parameter above it.

## Sources

- F. Alcalde Cuesta, G. Guerberoff, Á. Lozano Rojo, "Absorption and fixation times for evolutionary processes on graphs", *Royal Society Open Science* 13(11) (2026), 260131, <https://doi.org/10.1098/rsos.260131> (preprint arXiv:2601.09737).
