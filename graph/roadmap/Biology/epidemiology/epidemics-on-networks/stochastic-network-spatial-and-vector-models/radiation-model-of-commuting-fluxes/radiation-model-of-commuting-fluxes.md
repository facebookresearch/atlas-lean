# Radiation model of commuting fluxes

Consider locations $i$ and $j$ with population $m_i > 0$ and $n_j > 0$ respectively (so $n_j = m_j$), at distance $r_{ij}$ from each other, and denote with $s_{ij}$ the total population in the circle of radius $r_{ij}$ centred at $i$, its boundary included (excluding the source and destination population). Let $T_i$ be the total number of commuters that start their journey from location $i$. The average flux $T_{ij}$ from $i$ to $j \ne i$, as predicted by the radiation model, is

$$T_{ij} = T_i\, \frac{m_i\, n_j}{(m_i + s_{ij})(m_i + n_j + s_{ij})}. \tag{1}$$

## Remarks

Simini, González, Maritan and Barabási define $T_i$ as $\sum_{j \ne i} T_{ij}$ and write: "is the total number of commuters that start their journey from location $i$, which is proportional to the population of the source location" (main text, after equation (2)). Of the probability $p_{ij}$ that a commuter from $i$ is absorbed in $j$, the factor of $T_i$ in (1) (Supplementary Information, equation (S2)), they write: "The distribution (S3) is normalized because" $\sum_{j \ne i} p_{ij} = 1$ (Supplementary Information, Section 2). For a finite system this fails: when no two destinations are at the same distance from $i$, $\sum_{j \ne i} p_{ij} = 1 - m_i/M < 1$, and the fluxes (1) add up to fewer than $T_i$ whenever $T_i > 0$, see the Expansion.

They also write that "a key difference between the radiation model (2) and the gravity law (1) is that the variable of (2) is not the distance $r_{ij}$, but $s_{ij}$. Thus the commuting flux depends not only on $m_i$ and $n_j$ but also on the population $s_{ij}$ of the region surrounding the source location" (main text).

The sources leave implicit that the populations are positive, which the denominators of (1) need, and whether the circle includes its boundary, which matters only when another location lies at distance exactly $r_{ij}$ from $i$.

## Expansion

The model arises from a decision process in which each commuter takes the closest job offer whose benefit exceeds the best offer at home, with offers proportional to population; the probability that a commuter from $i$ lands in $j$ is the expression multiplying $T_i$. The first term of the split below is the probability that no acceptable offer occurs within $s_{ij}$, and the second removes the probability that none occurs within $s_{ij} + n_j$. In metapopulation models of influenza-like illness in three European countries, radiation-model networks reproduced census commuting well and gave slower epidemic arrival than census networks. They matched the order of invasion better than mobile-phone proxies for centrally seeded epidemics, while phone proxies did better for peripheral seeds.

The following is derived here, not stated in the source. Each factor of $T_i$ in (1) splits as

$$\frac{m_i n_j}{(m_i + s_{ij})(m_i + n_j + s_{ij})} = \frac{m_i}{m_i + s_{ij}} - \frac{m_i}{m_i + n_j + s_{ij}}.$$

In a finite system with total population $M$, if the destinations $j_1, j_2, \dots, j_L$ of $i$ are ordered by increasing distance from $i$ with no ties, then $s_{i j_1} = 0$ and $s_{i j_{\ell+1}} = s_{i j_\ell} + n_{j_\ell}$, the sum telescopes, and the total predicted outflow is

$$\sum_{j \ne i} T_{ij} = T_i\left(1 - \frac{m_i}{m_i + \sum_{j \ne i} n_j}\right) = T_i\left(1 - \frac{m_i}{M}\right).$$

So, when $T_i > 0$, the model assigns fewer than $T_i$ commuters, and the shortfall $T_i - \sum_{j \ne i} T_{ij} = T_i m_i / M$ is the fraction $m_i / M$ of $T_i$; when $T_i = 0$, every flux and the outflow are $0$. The fraction need not be small: with two locations of equal population, $m_i / M = 1/2$, and each location sends half of its commuters to the other. The flux depends on distance only through the intervening population $s_{ij}$, so it does not change when the region is stretched or compressed in a way that preserves the distance order of destinations.

## Sources

- F. Simini, M. C. González, A. Maritan, A.-L. Barabási, "A universal model for mobility and migration patterns", *Nature* 484 (2012) 96–100, main text (equation (2) and the text after it) and Supplementary Information, Section 2 (equations (S2) and (S3)), <https://doi.org/10.1038/nature10856>; preprint version arXiv:1111.0586v2 (2012), <https://doi.org/10.48550/arXiv.1111.0586>.
- M. Tizzoni, P. Bajardi, A. Decuyper, et al., "On the use of human mobility proxies for modeling epidemics", PLoS Computational Biology 10(7) (2014) e1003716, Materials and Methods, radiation model Eq. (1), and Results, "Epidemic simulations", <https://doi.org/10.1371/journal.pcbi.1003716> (PMC4091706).
