# Monotonicity of Betti numbers along a graph filtration

Let $\mathcal X=(V,w)$ be a weighted complete graph on $p\ge1$ nodes with pairwise distinct positive weights, with binary networks $\mathcal X_\epsilon$ and graph filtration $\mathcal X_{w_{(0)}}\supseteq\cdots\supseteq\mathcal X_{w_{(q)}}$, where $q=p(p-1)/2$, as in the [graph filtration](graph-filtration-of-a-weighted-complete-graph.md). For every $\epsilon\ge0$, if $\mathcal X_\epsilon$ has $q_\epsilon$ edges, then

$$
\beta_0(\mathcal X_\epsilon)-\beta_1(\mathcal X_\epsilon)=p-q_\epsilon .
$$

For $k=1,\dots,q$,

$$
\beta_0(\mathcal X_{w_{(k)}})-\beta_0(\mathcal X_{w_{(k-1)}})\in\{0,1\},\qquad \beta_1(\mathcal X_{w_{(k)}})-\beta_1(\mathcal X_{w_{(k-1)}})\in\{-1,0\},
$$

so $\beta_0$ is nondecreasing and $\beta_1$ is nonincreasing along the graph filtration.

## Sources

- M. K. Chung, H. Lee, A. DiChristofano, H. Ombao and V. Solo, “Exact topological inference of the resting-state brain networks in twins”, *Network Neuroscience* 3(3) (2019), 674–694, <https://doi.org/10.1162/netn_a_00091> (PMC6663192): section “Betti numbers”, Theorem 1 and its proof, which gives the Euler characteristic $\chi=\beta_0-\beta_1=p-q$ of a graph with $p$ nodes and $q$ edges.
