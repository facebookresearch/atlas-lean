# The strong 2R conjecture for Hegselmann–Krause cluster locations and sizes

Dey, Etesami and Gopalan's Conjecture 2 predicts both **where the clusters lie** and **how many points they contain**. It concerns the [stationary renewal model on the line](finite-clusters-and-the-stationary-renewal-hk-model.md), not the spacings in a finite system. For each intensity $\lambda>0$, start with a simple stationary renewal process $\Xi_\lambda^{(0)}$ on $\mathbb R$ whose gap law has a density. Use discrete synchronous averaging over the closed ball of radius one, counting points with multiplicity.

**High-density hypothesis.** The authors work on a common probability space for the initial processes. Let $F_\lambda$ be the nondecreasing, right-continuous function with left limits such that $F_\lambda(0)=0$ and, for $x<y$,

$$
F_\lambda(y)-F_\lambda(x)=\Xi_\lambda^{(0)}((x,y]),
$$

where the right-hand side counts initial points. The *functional strong law* in Definition 3.3 requires $F_\lambda/\lambda\to\operatorname{Id}_{\mathbb R}$ uniformly on compact sets as $\lambda\to\infty$: on each compact $K\subset\mathbb R$, the supremum of $|F_\lambda(x)/\lambda-x|$ over $x\in K$ tends to zero.

**Conjecture 2 (2025).** Write $\Xi_\lambda^{(\infty)}$ for the time limit $\lim_{t\to\infty}\Xi_\lambda^{(t)}$ at fixed $\lambda$. Then the two predictions are:

**Locations.** The joint locations of the clusters of $\lim_{\lambda\to\infty}\lim_{t\to\infty}\Xi_\lambda^{(t)}$ are distributed as $\theta+2\mathbb Z$, with $\theta\sim\mathrm{Unif}(-1,1)$. One random shift translates the entire lattice. This specifies the law of the limiting locations, not an almost-sure limit for each gap; the clause gives no topology for the outer limit.

**Sizes.** Let $X_\lambda(i)$ be the number of points in the $i$-th cluster of $\Xi_\lambda^{(\infty)}$. As $\lambda\to\infty$, the source predicts the joint almost-sure convergence

$$
\bigl(X_\lambda(i)/\lambda\bigr)_{i\in\mathbb Z}
\xrightarrow{\mathrm{a.s.}} (\ldots,2,2,2,\ldots).
$$

The paper uses integer indices and calls this the “$i$-th cluster”; it gives no separate cluster-labeling rule in Conjecture 2. In particular, the random shift in the location law does not label cluster zero. The size clause does not specify uniform convergence over all indices.

**Status in the cited version.** In their unrefereed 2025 preprint, Theorem 3.1 claims almost-sure existence of the weak time limit at fixed intensity. Theorem 3.2, called the *weak* $2R$ conjecture there, claims that the **expected gap** between adjacent clusters of that time limit tends to $2$ as $\lambda\to\infty$. A limit for a mean is not a limit for every gap, and it does not give the joint sizes. The authors pose the two stronger clauses as a conjecture and give simulation evidence in §5, not a proof.

## Depends on

- [From finite Hegselmann–Krause clusters to a stationary renewal model](finite-clusters-and-the-stationary-renewal-hk-model.md)

## Proof depends on

No proof is supplied for either clause in the cited version.

## Sources

- P. S. Dey, S. R. Etesami and A. S. Gopalan, [“The 2R-conjecture for the Hegselmann–Krause model: a proof in expectation and new directions”](https://arxiv.org/abs/2508.08299v1), arXiv:2508.08299v1 (2025), §§2.1 and 3.1 (indexing and model), §3.3, p. 5 (Definition 3.3, Conjecture 2(1)–(2), Theorems 3.1–3.2), and §5 (simulations).
