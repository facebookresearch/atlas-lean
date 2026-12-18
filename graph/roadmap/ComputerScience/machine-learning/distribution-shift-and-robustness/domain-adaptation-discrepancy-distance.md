# Domain adaptation bounds via the discrepancy distance

Mansour, Mohri and Rostamizadeh introduced the discrepancy distance between source and target distributions, bounded the target loss of any hypothesis in terms of it for general losses, and showed it can be estimated from finite samples.

**Theorem (Mansour–Mohri–Rostamizadeh, 2009).** Let $H$ be a class of measurable functions $X \to Y$ and $L : Y \times Y \to [0, \infty)$ a measurable loss that is symmetric and satisfies the triangle inequality (for example $L(y, y') = |y - y'|$, or a metric). Let $P, Q$ be distributions on $X$ and $f_P, f_Q : X \to Y$ measurable labeling functions, and assume that $\mathbb{E}_{x \sim P}L(g(x), g'(x))$ and $\mathbb{E}_{x \sim Q}L(g(x), g'(x))$ are finite for all $g, g' \in H \cup \{f_P, f_Q\}$ (automatic when $L$ is bounded); without this, the discrepancy below can be the undefined difference $\infty - \infty$. Define the discrepancy

$$
\mathrm{disc}_L(P, Q) = \sup_{h, h' \in H}\bigl|\mathcal{L}_P(h, h') - \mathcal{L}_Q(h, h')\bigr|, \qquad \mathcal{L}_P(h, h') = \mathbb{E}_{x \sim P}L(h(x), h'(x)).
$$

With $f_P$ and $f_Q$ the source and target labeling functions, let $h_P^* \in \arg\min_{h \in H}\mathcal{L}_P(h, f_P)$ and $h_Q^* \in \arg\min_{h \in H}\mathcal{L}_Q(h, f_Q)$ (assumed to exist). Then for every $h \in H$,

$$
\mathcal{L}_Q(h, f_Q) \le \mathcal{L}_Q(h_Q^*, f_Q) + \mathcal{L}_P(h, h_P^*) + \mathrm{disc}_L(P, Q) + \mathcal{L}_P(h_P^*, h_Q^*).
$$

Moreover, if $L$ is bounded by $M$ and $\{x \mapsto L(h(x), h'(x)) : h, h' \in H\}$ has Rademacher complexity $\mathfrak{R}_m$ under samples of size $m$, then for empirical distributions $\hat P, \hat Q$ of $m$ and $n$ i.i.d. samples, with probability at least $1 - \delta$, $\mathrm{disc}_L(P, Q) \le \mathrm{disc}_L(\hat P, \hat Q) + 2\mathfrak{R}_m + 2\mathfrak{R}_n + 3M\bigl(\sqrt{\log(4/\delta)/(2m)} + \sqrt{\log(4/\delta)/(2n)}\bigr)$.

## Expansion

By the triangle inequality, $\mathcal{L}_Q(h, f_Q) \le \mathcal{L}_Q(h, h_Q^*) + \mathcal{L}_Q(h_Q^*, f_Q)$. Since $h, h_Q^* \in H$, the definition of the discrepancy gives $\mathcal{L}_Q(h, h_Q^*) \le \mathcal{L}_P(h, h_Q^*) + \mathrm{disc}_L(P, Q)$, and another triangle inequality gives $\mathcal{L}_P(h, h_Q^*) \le \mathcal{L}_P(h, h_P^*) + \mathcal{L}_P(h_P^*, h_Q^*)$; combining these yields the bound. The estimation bound follows from uniform convergence of $\mathcal{L}_{\hat P}(h, h')$ to $\mathcal{L}_P(h, h')$ (and similarly for $Q$) over all pairs $(h, h')$, using the standard Rademacher generalization bound for the bounded class of pairwise losses.

Key unstated prerequisites needed before this node is ready for formalization:

- The discrepancy distance between distributions relative to a hypothesis class and a loss.
- Triangle-inequality decompositions of the target loss.
- Rademacher-complexity uniform convergence for classes of pairwise losses.

## Depends on

- [H-Delta-H divergence and domain adaptation bound](h-delta-h-divergence-and-domain-adaptation-bound.md)

## Proof depends on

- [H-Delta-H divergence and domain adaptation bound](h-delta-h-divergence-and-domain-adaptation-bound.md)
- [Rademacher generalization bound for bounded function classes](../generalization-bounds-and-concentration/rademacher-and-margin-bounds/rademacher-generalization-bound.md)

## Sources

- Y. Mansour, M. Mohri and A. Rostamizadeh, "Domain adaptation: learning bounds and algorithms", Proceedings of the 22nd Conference on Learning Theory (COLT 2009), [COLT 2009 proceedings](https://www.cs.mcgill.ca/~colt2009/papers/003.pdf) (discrepancy distance, the target-loss bound and its finite-sample estimation).
