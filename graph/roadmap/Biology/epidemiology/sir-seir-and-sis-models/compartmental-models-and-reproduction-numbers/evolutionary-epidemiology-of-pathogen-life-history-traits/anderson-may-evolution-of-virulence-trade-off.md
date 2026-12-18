# Anderson–May evolution of virulence trade-off theorem

This node covers R. M. Anderson and R. M. May's evolution-of-virulence trade-off theorem (1982) for directly transmitted microparasites. In an SIR-type host–pathogen model with susceptible host density $N > 0$ at the disease-free equilibrium, host natural mortality $\mu > 0$, recovery rate $\gamma \ge 0$, disease-induced mortality (virulence) $\alpha \ge 0$, and transmission rate $\beta(\alpha)$ coupled to virulence via a trade-off, the basic reproduction number of a strain with virulence $\alpha$ is

$$
R_0(\alpha) = \frac{\beta(\alpha)\, N}{\mu + \gamma + \alpha}.
$$

When infection with one strain precludes infection by others (no superinfection), strains of every virulence die out except those that maximize the basic reproduction number (Bremermann and Thieme, 1989, for a modified Anderson–May model with a host carrying capacity), so natural selection maximizes $R_0(\alpha)$. If $\beta : [0, \infty) \to [0, \infty)$ is twice differentiable with $\beta(0) = 0$, $\beta'(\alpha) > 0$, $\beta''(\alpha) < 0$ (diminishing returns in transmission from higher within-host replication), and $\lim_{\alpha\to\infty} \beta'(\alpha) = 0$, then there exists a unique strictly positive evolutionarily stable virulence $\alpha^* \in (0, \infty)$ characterized by the marginal-value tangency condition

$$
\beta'(\alpha^*) = \frac{\beta(\alpha^*)}{\mu + \gamma + \alpha^*},
$$

and $\alpha^*$ is strictly increasing in background host mortality $\mu$ and recovery rate $\gamma$.

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Multi-strain SIR model parameterized by strain virulence $\alpha \ge 0$ with transmission trade-off $\beta(\alpha)$, and proof that invasion fitness of a mutant strain $\alpha'$ in a resident $\alpha$ equilibrium has the sign of $R_0(\alpha') - R_0(\alpha)$.
2. Proof of existence and uniqueness of the optimal virulence $\alpha^* > 0$ under strict concavity of $\beta$ and exact marginal-tangency characterization $\beta'(\alpha^*) = \beta(\alpha^*)/(\mu + \gamma + \alpha^*)$.
3. Comparative statics proving $\partial \alpha^* / \partial \mu > 0$ and $\partial \alpha^* / \partial \gamma > 0$ via implicit differentiation.

## Sources

- R. M. Anderson and R. M. May, "Coevolution of hosts and parasites", *Parasitology* 85 (1982), 411–426.
- H. J. Bremermann and H. R. Thieme, "A competitive exclusion principle for pathogen virulence", *Journal of Mathematical Biology* 27 (1989), 179–190. <https://doi.org/10.1007/BF00276102>
- M. A. Nowak and R. M. May, "Superinfection and the evolution of parasite virulence", *Proceedings of the Royal Society of London B* 255 (1994), 81–89.
