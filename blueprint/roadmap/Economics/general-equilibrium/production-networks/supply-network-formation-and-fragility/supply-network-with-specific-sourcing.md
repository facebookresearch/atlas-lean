# Supply network with specific sourcing

There is a finite set $I$ of products, and each product $i$ has a continuum $V_i = \{i\} \times [0, 1]$ of varieties.

- *Inputs and depths.* Product $i$ requires the inputs $I(i) \subseteq I$. Each variety $v$ has a depth $d(v) \in \mathbb{Z}_{\ge0}$, and depths are distributed according to a probability measure $\mu$ on $\mathbb{Z}_{\ge0}$.
- *Potential suppliers.* A variety $v \in V_i$ with $d(v) > 0$ has, for each $j \in I(i)$, a finite set $PS_j(v)$ of potential suppliers. These are distinct varieties of $j$ of depth $d(v) - 1$, drawn uniformly and independently.
- *Operational links.* Each potential supply relationship is *operational* independently with probability $x \in [0, 1]$, the *relationship strength*, and the operational ones form the actual suppliers $S_j(v)$. Varieties of depth $0$ may source from all of $V_j$.
- *Regularity.* The network is *regular* with complexity $m$ and multisourcing $n$ if $|I(i)| = m$ for every product and $|PS_j(v)| = n$ for every required input of every variety of positive depth.

A variety is *functional* if it can produce positive output. Depth-$0$ varieties are always functional, and a variety of depth $d > 0$ is functional if and only if, for each required input $j$, some actual supplier in $S_j(v)$ is functional. The *reliability* is $\rho(x, \mu) = \sum_d\mu(d)\tilde\rho(x, d)$, where $\tilde\rho(x, d)$ is the probability that a variety of depth $d$ is functional.

*Production and preferences.* Variety $v$ is produced with Cobb–Douglas constant-returns technology from labor and, for each required input, a perfect-substitute aggregate of its actual suppliers' goods. One unit of labor is supplied inelastically. The household's consumption is $C = \kappa\bigl(\int_V q_v^{\eta_C}\,dv\bigr)^{1/\eta_C}$ with $\frac12 < \eta_C < 1$ and $\kappa > 0$, and equilibrium is competitive, with monopolistic pricing of consumption goods.

## Depends on

None.

## Proof depends on

None.

## Sources

- M. Elliott, B. Golub and M. V. Leduc, "Supply network formation and fragility", *American Economic Review* 112(8):2701–2747, 2022, <https://doi.org/10.1257/aer.20210220>: Section 2 (products, varieties, the potential and realized supply networks, production (1) and preferences (2)) and Section 3.1 (functional varieties, regular networks, reliability). Locators are to the working paper printed October 9, 2020, whose text was read, with page numbers as printed; the published numbering was not checked. Pages 5–8.
