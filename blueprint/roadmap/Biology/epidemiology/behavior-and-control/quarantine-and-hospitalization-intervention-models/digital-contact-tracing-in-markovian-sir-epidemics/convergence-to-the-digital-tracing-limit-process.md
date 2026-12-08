# Convergence to the digital-tracing limit process

This page concerns the early phase of a Markovian SIR epidemic with app-based digital contact tracing in a large population. It asks which process the epidemic, started by one infective, approaches as the population size grows.

In a homogeneously mixing population of size $n$, a Markovian SIR epidemic has contact rate $\beta$, natural recovery rate $\gamma$ and diagnosis rate $\delta$. Each infective makes contacts at rate $\beta$ with individuals chosen uniformly at random, and a contacted susceptible is infected at once. Each individual independently uses a tracing app with probability $\pi \in (0,1]$. When an infectious app-user is diagnosed, all app-using contacts (infector and infectees) are instantly traced, tested and isolated, and those who were infected trigger tracing among their own app-using contacts, and so on. Write $E^{(n)}_D$ for this epidemic, started with one infective and the rest susceptible.

Write $E_D$ for the following process. It starts with one ancestor of the same type (app-user or non-app-user) as the initial infective. Each alive (infectious) individual gives birth to app-users at rate $\beta\pi$ and to non-app-users at rate $\beta(1-\pi)$, and stops giving births when it recovers naturally (rate $\gamma$) or is diagnosed (rate $\delta$). When an app-user is diagnosed, all its app-using offspring, and its parent if that parent is an app-user, are diagnosed at the same time, and so on, also through individuals who have already recovered.

**Proposition.** Started from one infective, the epidemic converges on finite time intervals, as $n \to \infty$, to a limit process: on any finite time interval, $E^{(n)}_D$ converges in distribution to $E_D$ as $n \to \infty$.

## Sources

- Tom Britton and Dongni Zhang, "Epidemic models with digital and manual contact tracing", Advances in Applied Probability 57 (2025), 1430–1455, <https://doi.org/10.1017/apr.2025.15>; numbering as in arXiv:2211.12869: Section 3.1, the proposition on convergence to the limit process $E_D$ (label prop:earlyapprox_dct).
