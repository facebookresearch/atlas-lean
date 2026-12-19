# Absorption and fixation times of critical Bernoulli proliferation on a complete graph

Let $V$ be a set of $N \ge 2$ vertices and $K_N$ the complete graph on $V$; mutants have relative fitness $r > 0$. At each step a vertex $v$ is chosen with probability proportional to fitness ($r$ for a mutant, $1$ for a resident). In the **Moran process** a uniformly chosen neighbour of $v$ receives a copy of $v$'s type. In **Bernoulli proliferation** with parameter $p \in (0, 1]$ ([transition matrix](../../../evolutionary-games-graphs-and-within-host-models/proliferation-processes-on-evolutionary-graphs/bernoulli-matrix.md)), residents still replace one random neighbour, but a mutant at $v$ turns all its neighbours into mutants with probability $p$ (and nothing happens otherwise). Write $\Phi^M(r)$ for the [fixation probability](../../../evolutionary-games-graphs-and-within-host-models/evolutionary-dynamics-on-graphs/fixation-prob-2.md) of a single mutant placed at a uniformly random vertex under the Moran process, $\Phi^B(r, p)$ for the [mean fixation probability](../../../evolutionary-games-graphs-and-within-host-models/proliferation-processes-on-evolutionary-graphs/mean-fixation-prob.md) of Bernoulli proliferation, and $\tau_1$ and $T_1$ for the [mean absorption time](../../../evolutionary-games-graphs-and-within-host-models/proliferation-processes-on-evolutionary-graphs/mean-absorption-time.md) and the [mean fixation time](../../../evolutionary-games-graphs-and-within-host-models/proliferation-processes-on-evolutionary-graphs/mean-fixation-time.md), with superscripts $M$ and $B$.

Let $p_c(r) \in (0, 1]$ be, for every large $r$, a parameter with $\Phi^B(r, p_c(r)) = \Phi^M(r)$. Then, with $H_{N-1} = \sum_{j=1}^{N-1} 1/j$,

$$\lim_{r \to \infty} \frac{\tau_1^M(r)}{\tau_1^B(r, p_c(r))} = \lim_{r \to \infty} \frac{T_1^M(r)}{T_1^B(r, p_c(r))} = (N - 1) H_{N-1} .$$

## Sources

- F. Alcalde Cuesta, G. Guerberoff, Á. Lozano Rojo, "Absorption and fixation times for evolutionary processes on graphs", *Royal Society Open Science* 13(11) (2026), 260131, Theorems 2.1-2.4, Proposition 2.1, Propositions 3.1-3.5, <https://doi.org/10.1098/rsos.260131> (preprint arXiv:2601.09737).
