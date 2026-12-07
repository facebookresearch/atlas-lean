# Concentration of the site clustering statistic

On a large phylogeny, a site's rate can be read from how many well-chosen leaf pairs agree at that site. This page asks how far this site clustering statistic can stray from its conditional mean given the site's rate.

Consider the rates-across-sites $r$-state Poisson model on a phylogeny $T$ with $n$ leaves, edge weights in $[f,g]$ (where $0 < f \le g$) and tree metric $d$, the sum of the edge weights along the path between two leaves. The site rates $\Lambda_1,\dots,\Lambda_k$ are i.i.d., and $\sigma^i_a$ is the state of leaf $a$ at site $i$. Given $\Lambda_i$, site $i$ follows the $r$-state Poisson model on $T$ with every edge weight multiplied by $\Lambda_i$. Let $\pi$ be the uniform distribution on the $r$ states, $q_\infty = \sum_x \pi_x^2$ and $p_\infty = 1 - q_\infty$. Fix $M > 0$. Call a set $\Upsilon$ of leaf pairs **$\gamma_s$-sparse** if the paths of distinct pairs in $\Upsilon$ are edge-disjoint, $|\Upsilon| \ge \gamma_s n$, and $2f \le d(a,b) \le M$ for every $(a,b) \in \Upsilon$; a greedy procedure produces one with $\gamma_s = 2^{-2\lfloor M/f\rfloor - 2}$. For a site $i$ define

$$\mathcal U_i = \frac{1}{|\Upsilon|}\sum_{(a,b)\in\Upsilon} p_\infty^{-1}\big[\mathbf 1\{\sigma^i_a = \sigma^i_b\} - q_\infty\big], \qquad U_\Upsilon(\lambda) = \frac{1}{|\Upsilon|}\sum_{(a,b)\in\Upsilon} e^{-\lambda d(a,b)},$$

so that $\mathbb E[\mathcal U_i \mid \Lambda_i] = U_\Upsilon(\Lambda_i)$.

**Proposition.** For a $\gamma_s$-sparse $\Upsilon$ and every $\zeta > 0$ there is $c = c(M,f) > 0$ with
$$\mathbb P\big[\,|\mathcal U_i - U_\Upsilon(\Lambda_i)| \ge \zeta \,\big|\, \Lambda_i\big] \le 2\exp(-c\,\zeta^2 n) \quad \text{a.s.}$$

## Expansion

Under the Poisson model $\mathbb P[\sigma_a = \sigma_b] = q_\infty + p_\infty e^{-d(a,b)}$, so after centring and scaling each term has conditional mean $e^{-\Lambda_i d(a,b)}$. Given $\Lambda_i$, edge-disjoint paths make the indicators functions of disjoint sets of independent edge channels, hence conditionally independent; Hoeffding's inequality over $|\Upsilon| \ge \gamma_s n$ terms gives the concentration bound. In practice $\Upsilon$ is unknown and is built from estimated agreement frequencies, which need only $k \ge C\log n$ sites.

## Sources

- Elchanan Mossel, Sebastien Roch, "Identifiability and inference of non-parametric rates-across-sites models on large-scale phylogenies", arXiv (2011). Section 3, Proposition 4 (Concentration of $\mathcal U_i$). <https://doi.org/10.48550/arXiv.1108.0129>. Published version: Journal of Mathematical Biology 67(4) (2013), 767–797, <https://doi.org/10.1007/s00285-012-0571-4>; the locator above refers to the arXiv version.
