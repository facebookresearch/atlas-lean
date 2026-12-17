# Driver-accumulation Wright–Fisher model

Fix integers $d \ge k \ge 1$ (the number of susceptible driver genes and the number of driver mutations that defines cancer), a per-gene mutation probability per cell division $u$ with $0 < u < 1$, and a selective advantage $s \ge 0$ per driver mutation. Cells are tracked by their **error class** $j \in \{0, 1, \dots, k\}$: class $j < k$ holds the cells with exactly $j$ mutated drivers, and class $k$ the cells with at least $k$. A generation is a vector $m = (m_0, \dots, m_k)$ of class counts in $\mathbb N^{k+1}$, with class frequencies $x_j = m_j / \sum_{i=0}^{k} m_i$; the empty generation, with $\sum_i m_i = 0$, has every frequency $0$.

The relative fitness of class $j$ is

$$w_j = \frac{(1+s)^j}{\sum_{\ell=0}^{k} (1+s)^\ell x_\ell}.$$

A child of a parent in class $i$ lies in class $j$ with probability

$$c_{ij} = \begin{cases} \binom{d-i}{j-i}\, u^{\,j-i} (1-u)^{\,d-j} & \text{if } i \le j < k, \\ 0 & \text{if } j < i \text{ and } j < k, \\ \Pr\big[\mathrm{Bin}(d-i, u) \ge k-i\big] & \text{if } j = k, \end{cases}$$

and a cell of the next generation lies in class $j$ with probability

$$\theta_j = \sum_{i=0}^{k} w_i\, x_i\, c_{ij}, \qquad j = 0, \dots, k.$$

Given population sizes $N : \mathbb N \to \mathbb N$, an arbitrary sequence, and a generation-$0$ state $\bar m \in \mathbb N^{k+1}$, the **path law** is the law of the sequence of generations $(G_t)_{t \ge 0}$, $G_t \in \mathbb N^{k+1}$, built by the Ionescu-Tulcea theorem from the following transitions, started at generation $0$ from $G_0 = \bar m$. Given $G_0, \dots, G_t$, the next generation is

$$G_{t+1} \sim \mathrm{Multinomial}\big(N(t+1);\ \theta_0, \dots, \theta_k\big),$$

with $\theta$ computed at the frequencies of $G_t$, if $G_t$ has at least one cell; if $G_t$ is the empty generation, then $G_{t+1}$ is the empty generation. The size $N(0)$ is not used, since generation $0$ is the given state $\bar m$.

## Expansion

The binomial factor counts the ways to choose which $j-i$ of the remaining $d-i$ genes mutate, each independently with probability $u$, while the other $d-j$ stay unmutated. See [The waiting time to cancer](../../waiting-time.md) for the waiting time to cancer of a sequence of generations, and [Class probabilities sum to one](../../sum-class-prob.md) for $\sum_{j=0}^{k} \theta_j = 1$.

## Remarks

**The source's claims beyond the statement above.** Cells are represented by their genotypes, each a string of $d = 100$ binary entries, one for each potential driver gene; the population starts homogeneous, made of wild-type cells, represented by the string of all zeros; in each generation $N(t)$ genotypes are drawn, with replacement, out of the generation before; for large populations, following every possible mutant in simulation is infeasible, but since only the earliest appearance of any $k$-fold mutant matters ($k = 20$), it is enough to follow the $k + 1$ mutant error classes, that is, the number $N_j(t)$ of $j$-fold mutants for each $j = 0, \dots, k$, generation by generation. (Beerenwinkel et al. 2007, Methods, "Wright-Fisher process")

By the mean growth rate found in [45], an adenoma needs about 11 years to grow across the range of cell counts that the source gives. (Beerenwinkel et al. 2007, Methods, "Wright-Fisher process")

Cell turnover is assumed to be one per day [27]. (Beerenwinkel et al. 2007, Introduction)

## Sources

- N. Beerenwinkel, T. Antal, D. Dingli, A. Traulsen, K. W. Kinzler, V. E. Velculescu, B. Vogelstein and M. A. Nowak, "Genetic progression and the waiting time to cancer", PLoS Computational Biology 3(11) (2007), e225, Introduction and Methods ("Wright-Fisher process"), <https://doi.org/10.1371/journal.pcbi.0030225>, PMCID: PMC2065895.
