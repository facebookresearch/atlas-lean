# Site fixation probabilities and the neutral substitution rate

**Setting.** A haploid asexual population occupies $N$ sites, each always holding one individual. At each time step a replacement event occurs: a random set of sites is refilled by offspring of other sites, drawn from a fixed distribution (the replacement rule) that does not depend on the alleles present, since all variants are neutral. Let $e_{ij} \ge 0$ be the marginal probability that, in one step, the occupant of site $j$ is replaced by an offspring of site $i$. Define the birth and death (turnover) rates

$$b_i = \sum_{j=1}^{N} e_{ij}, \qquad d_i = \sum_{j=1}^{N} e_{ji}, \qquad B = \sum_i b_i = \sum_i d_i ,$$

assume $B > 0$, and measure time in generations of $N/B$ steps. Assume that fixation is possible: for some site $i$ there are finitely many replacement events, not necessarily distinct and each of positive probability, whose occurrence one after the other leaves no individual other than the initial occupant of site $i$ and its descendants. Here a replacement event consists of a set of replaced sites together with, for each of them, the site whose offspring refills it, and its probability is the one that the replacement rule gives it.

**Site fixation probabilities.** Follow two types, mutant and resident, under the replacement rule: every offspring has the type of its parent, and no mutation occurs after the start. Let $\rho_i$ be the probability that, when the population starts with one mutant at site $i$ and residents at the other $N - 1$ sites, the mutants eventually occupy every site. Then $(\rho_1,\dots,\rho_N)$ is the unique solution of

$$d_i \rho_i = \sum_{j=1}^{N} e_{ij}\rho_j \quad (i = 1,\dots,N), \qquad \sum_{i=1}^{N}\rho_i = 1 .$$

The quantity $\rho_i$ is the reproductive value of site $i$.

**Substitution rate.** Mutation enters only through the rate at which new mutants appear. If each birth carries a new mutation with probability $0 < u \ll 1$, the expected number of new mutations per generation is $N u$, a fraction $d_i/B$ of them at site $i$, and the fate of each is described by the probability $\rho_i$ of a single mutant above, in which no further mutation occurs. The overall fixation probability of a new mutation and the substitution rate per generation, the product of this probability with $N u$, are then

$$\rho = \frac{1}{B}\sum_{i=1}^{N} d_i\rho_i, \qquad K = N u \rho = \frac{N u}{B}\sum_{i=1}^{N} d_i \rho_i .$$

Equivalently, since $\bar\rho = 1/N$ and $\bar d = B/N$ (bars denote averages over sites),

$$K > u \iff \overline{d\rho} > \bar d\,\bar\rho ,$$

so the clock is accelerated exactly when turnover and reproductive value are positively correlated across sites, and slowed exactly when they are negatively correlated.

## Depends on

- [Long-run expected calendar-time rate of neutral substitution](../../../long-run-neutral-substitution-rate-law-of-large.md)

## Proof depends on

- [Absorption is certain when every state reaches the absorbing set](../../../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/absorption-probabilities-of-finite-markov-chains/sum-lim-under-pow-apply-eq-one.md)
- [Unique stationary distribution of a stochastic matrix with a state reachable from all](../../../../../Probability/markov-chains/mixing-times-and-card-shuffling/convergence-theorem-for-finite-markov-chains/exists-unique-stationary-of-reachable.md)
- [Invariant vectors of a stochastic matrix with a unique stationary distribution](../../../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/finite-markov-chains/eq-smul-of-vec-mul-eq-self.md)

## Expansion

The number $\rho_i$ is also the probability that the whole population eventually descends from the individual now at site $i$, and exactly one site holds such an ancestor, giving $\sum_i \rho_i = 1$. Take one time step and condition on the whole replacement event, with its set $R$ of replaced sites and the parent of each: afterwards the individual first at site $i$ and its new offspring hold the sites $j \in R$ refilled from $i$, together with site $i$ itself when $i \notin R$. The eventual ancestor is at one of several sites with a probability that is the sum of their $\rho_j$, so $\rho_i = (1 - d_i)\rho_i + \sum_j e_{ij}\rho_j$, which is the balance equation $d_i\rho_i = \sum_j e_{ij}\rho_j$; together with $\sum_i \rho_i = 1$ it has only this solution under the assumption that fixation is possible. A fraction $d_i/B$ of all births, hence of all new mutations, occurs at site $i$, which gives $\rho$ and $K$. In a well-mixed population ($e_{ij}$ constant) or whenever all sites are equivalent under a symmetry, $\rho_i = 1/N$ and Kimura's identity $K = u$ is recovered. In units of time steps the rate is $\tilde K = u\sum_i d_i\rho_i$.

## Sources

- B. Allen, C. Sample, Y. Dementieva, R. C. Medeiros, C. Paoletti and M. A. Nowak, "The molecular clock of neutral evolution can be accelerated or slowed by asymmetric spatial structure", PLoS Computational Biology 11 (2015), e1004108, Results, subsection "Obtaining the neutral substitution rate", Eqs. (1)–(4), and "Effects of spatial structure", and Methods, "Class of Models", Assumption 1 (the fixation assumption of the Setting), "The evolutionary Markov chain" (two types, no mutation after the start) and "Basic results on fixation probabilities" (the definition of $\rho_i$, Theorems 1 to 3), <https://doi.org/10.1371/journal.pcbi.1004108>, PMCID PMC4342344. After Assumption 1 the article says that it is equivalent to a reachability condition on the graph of the $e_{ij}$; this page assumes Assumption 1 itself. The article does not print the conditions $B > 0$ and $u > 0$ that this page adds.
