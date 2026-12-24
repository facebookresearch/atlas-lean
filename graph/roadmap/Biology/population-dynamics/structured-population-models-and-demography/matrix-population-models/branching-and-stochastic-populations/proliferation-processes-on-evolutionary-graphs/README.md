# Proliferation processes on evolutionary graphs

Let $G=(V,E)$ be a connected simple undirected graph on $N\ge 2$ vertices, each occupied by one individual. Mutants have fitness $r>0$ and residents fitness $1$. At each step an individual is chosen to reproduce with probability proportional to its fitness. A resident replaces a uniformly chosen neighbour by a resident. A mutant at $v$ acts according to one of three rules:

- **Moran** ($M$): replace a uniformly chosen neighbour by a mutant.
- **Bernoulli proliferation** ($B$): with probability $p$, turn all neighbours of $v$ into mutants; otherwise do nothing.
- **Binomial proliferation** ($b$): turn each neighbour of $v$ into a mutant independently with probability $p$.

For both proliferation rules, $0<p\le 1$. Start with one mutant. Write $\Phi_1$ for the fixation probability, $\tau_1$ for the expected number of steps until fixation or extinction, and $T_1$ for the expected number of steps until fixation conditional on fixation. Each mean is the uniform average over starting vertices: for $T_1$, condition separately at each vertex before averaging. The absorption and fixation time ratios are

$$\rho^\beta(r,p)=\frac{\tau_1^M(r)}{\tau_1^\beta(r,p)},\qquad P^\beta(r,p)=\frac{T_1^M(r)}{T_1^\beta(r,p)},\qquad \beta\in\{B,b\}.$$

## Results

- [Critical proliferation and fixation probability](critical-proliferation.md)
- [Time ratios on a complete graph at critical Bernoulli proliferation](critical-bernoulli-times-complete.md)
- [Time ratios on a cycle at critical Bernoulli proliferation](critical-bernoulli-times-cycle.md)
- [Time ratios on a star at critical Bernoulli proliferation](critical-bernoulli-times-star.md)

## Sources

- F. Alcalde Cuesta, G. Guerberoff, Á. Lozano Rojo, "Absorption and fixation times for evolutionary processes on graphs", *Royal Society Open Science* 13(11) (2026), 260131, <https://doi.org/10.1098/rsos.260131> (preprint arXiv:2601.09737).
