# Genetic distance across a geographic bottleneck

**Setting.** Take the metapopulation model whose limiting genetic distance between subpopulations $i$ and $j$ is $1 - \mathbb{E}(e^{-2b_\infty\tau_{ij}})$, where $\tau_{ij}$ is the meeting time of two independent random walks on the migration graph started at $i$ and $j$ with backward rates $\tilde M_{kp} = M_{pk}/N_k$ ([hitting-time formula](genetic-distance-as-a-hitting-time-of-two-random-walks.md)). Let $\mathcal{G}_1$ and $\mathcal{G}_2$ be two complete graphs on $d$ vertices, joined by a single edge $(v_1,v_2)$ with $v_k \in \mathcal{G}_k$. Set $M_{ij} = 1/d$ for every edge and $N_i = 1$, so that $\tilde M_{ij} = 1/d$: two well-mixed groups of demes connected through one bottleneck.

**Theorem.** Fix $c > 0$ and let the scaled mutation rate be $b_\infty = c/d$. As $d \to \infty$, for neighbouring demes $i,j$,

$$1 - \mathbb{E}\big(e^{-2b_\infty\tau_{ij}}\big) = \begin{cases} \dfrac{c}{1+c} + o(1), & i,j \in \mathcal{G}_1 \text{ or } i,j \in \mathcal{G}_2, \\[2mm] 1 - \dfrac{1 + 1/c}{d} + o\Big(\dfrac1d\Big), & i = v_1,\ j = v_2. \end{cases}$$

**Correction to the printed theorem.** The source's Theorem 6.1 prints the bridge case as $1 - \frac1d + o(\frac1d)$ "if $i = v_1$ and $j = v_2$". That is a slip: solving the paper's own linear system (25) exactly, reduced by symmetry to its five pair classes (II, IB, $\mathrm{I\bar I}$, $\mathrm{I\bar B}$, $\mathrm{B\bar B}$), gives $d\,\mathbb{E}(e^{-2b_\infty\tau_{v_1v_2}}) \to 1 + 1/c$, not $1$. Checks: for $d = 3, 4$ and $c = 1, 2$ the reduced solution matches the full $2d(2d-1)$-equation system (25) exactly in rational arithmetic; for $c = 1$, $d\,\mathbb{E}(e^{-2b_\infty\tau_{v_1v_2}}) = 1.4943,\ 1.9287,\ 1.9925,\ 1.99925$ at $d = 10, 10^2, 10^3, 10^4$; for $c = \tfrac12$ and $c = 2$ the values at $d = 10^4$ are $2.9986$ and $1.4994$. The within-group case $c/(1+c)$ is confirmed by the same computation, and the qualitative conclusion (bridge distance $\to 1$) is unchanged.

Thus the two demes at the ends of the bottleneck are directly connected by migration at the same rate as any other neighbouring pair, yet their genetic distance tends to $1$ (almost every locus differs), while neighbours within a group stay at a distance bounded away from $1$.

## Depends on

- [Genetic distance between subpopulations as a hitting time of two random walks](genetic-distance-as-a-hitting-time-of-two-random-walks.md)

## Expansion

Within one complete graph the two walks meet after a geometric number of jumps with parameter $1/d$; jumps occur at total rate of order $2$, so the meeting time is asymptotically exponential with mean of order $d/2$, and $\mathbb{E}(e^{-2(c/d)\tau})$ tends to $1/(1+c)$. The walks rarely leave their group before meeting. For $v_1$ and $v_2$, the first jump of either walk almost surely moves it into the interior of its own complete graph, after which the walks sit in different groups and can meet only after one of them crosses the single bridge, which takes time of order $d^2$; then $2b_\infty\tau$ is of order $d$ and this part of the Laplace transform is $O(1/d)$, which is of the same order as the chance $\approx 1/d$ that the walks meet at the first jump across the bridge. Both terms therefore enter at order $1/d$: the first jump gives $1/d$, and a meeting after a later bridge crossing gives an extra $1/(cd)$ (a crossing time of order $d^2$ discounted at mutation rate $2c/d$; the constant $1/c$ comes from the exact solution of (25)). The source's heuristic counts only the first term, which is where the printed $1 - 1/d$ comes from.

## Sources

- Verónica Miró Pina and Emmanuel Schertzer, "How does geographical distance translate into genetic distance?", *Stochastic Process. Appl.* 129(10) (2019), 3893–3921. <https://doi.org/10.1016/j.spa.2018.11.004>
- Preprint version (the locators in this item follow its numbering): Verónica Miró Pina and Emmanuel Schertzer, "How does geographical distance translate into genetic distance?", arXiv:1703.00357 (2017), Section 6, Theorem 6.1 (bridge case corrected above), its heuristics and system (25), <https://doi.org/10.48550/arXiv.1703.00357>.
