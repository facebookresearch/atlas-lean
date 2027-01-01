# Ascertainment-conditioned SNP likelihood and strict-clock calibration

When constant sites are removed from biallelic SNP data, each retained site's probability is divided by the probability that a site is variable. Under a strict clock with the scale-invariant prior $1/\kappa$, one internal node of known positive age and fixed substitution height fixes the clock rate, and with it absolute ages and effective population sizes.

**Setting.** Let $n$ species and $m \ge 2$ sampled lineages be given. The [model parameters](snpparameters.md) $\psi$ consist of:

- a rooted binary species tree on the $n$ species, with every stored coalescent-unit length nonnegative (including the root entry), independently of the substitution heights, each species labelling one leaf ([distinct taxa](distinct-taxa.md));
- the species of each sampled lineage;
- a height in expected substitutions and a population-size parameter $\theta > 0$ at each [vertex](tree-node.md);
- a mutation model.

The heights are nonnegative and do not increase from a parent vertex to its child along a [branch](is-branch.md). A model assigns to the [site patterns](site-pattern.md) $x \in \{0,1\}^m$ of an unlinked biallelic marker a law $P(x \mid \psi)$. Let $\mathcal{C}$ be the [constant patterns](constant-patterns.md), those constant across all sampled lineages, with the [variable patterns](variable-patterns.md) the rest. The [retention probability](retention-probability.md) $r(\psi) = 1 - \sum_{c \in \mathcal{C}} P(c \mid \psi)$ is assumed positive. The patterns of $S$ sites are independent, each with law $P(\cdot \mid \psi)$.

For a strict-clock rate $\kappa > 0$, the [absolute age](absolute-age.md) of a vertex is its height divided by $\kappa$. The [clock prior](clock-prior.md) has density $c/\kappa$ on $\kappa > 0$, for a constant $c > 0$. With $g > 0$ generations per unit of absolute time, the [per-generation mutation rate](per-generation-rate.md) is $\mu_g = \kappa/g$, and the [effective population size](effective-population-size.md) at a vertex is $N_e = \theta/(4\mu_g)$.

**Theorem.**

1. A site is variable with probability $r(\psi)$, and, conditioned on being variable, for each variable pattern $x$ its conditional probability is

    $$P(x \mid \psi, \text{variable}) = \frac{P(x \mid \psi)}{1 - \sum_{c \in \mathcal{C}} P(c \mid \psi)}.$$

2. Conditioned on all $S$ sites being variable, variable patterns $x_1, \dots, x_S$ have probability $\prod_{s=1}^{S} P(x_s \mid \psi)\, \bigl(1 - \sum_{c \in \mathcal{C}} P(c \mid \psi)\bigr)^{-S}$.
3. The duration of each branch, the difference of the absolute ages of its parent and child, is nonnegative and equals their height difference divided by $\kappa$.
4. The clock prior has infinite mass and is invariant under every rescaling $\kappa \mapsto a\kappa$ with $a > 0$.
5. If an internal vertex $v_0$, one with at least two species below it, has exact absolute age $A > 0$, then $\kappa$ is its height divided by $A$, and $\kappa$ is the only positive rate that gives $v_0$ the age $A$.
6. $\mu_g = \kappa/g > 0$, and at every vertex $N_e = \theta/(4\mu_g) = \theta g/(4\kappa) > 0$.

## Expansion

Removing constant sites is a selection event, and conditioning on it divides each pattern probability by the probability of being selected; ignoring it treats an excess of variable sites as evidence of high mutation rates or large populations. The prior $1/\kappa$ is invariant under rescaling of time units, because $\log \kappa$ is uniform, but being improper it cannot be used for marginal-likelihood model comparison. In simulations of 20-species trees with SNPs only, the conditioned likelihood recovered population sizes correctly (95% of 95% HPD intervals contained the truth) although the clock rate and $\theta$ were each underestimated by a factor of about three, whereas omitting the correction overestimated both by more than an order of magnitude and underestimated population sizes. Compared with concatenation, which ignores incomplete lineage sorting, the multispecies coalescent estimates were equally good for old nodes but avoided the overestimation of young node ages that concatenation showed, an overestimation that grew with population size. Applied to sea catfishes, the method supported a Miocene closure of the Isthmus of Panama.

## Sources

- Stange M, Sánchez-Villagra MR, Salzburger W, Matschiner M. Bayesian divergence-time estimation with genome-wide single-nucleotide polymorphism data of sea catfishes (Ariidae) supports Miocene closure of the Panamanian Isthmus. *Systematic Biology* 67:681–699 (2018), Materials and Methods (SNAPP analysis settings) and Results, experiments 4 and 5. DOI <https://doi.org/10.1093/sysbio/syy006>. PMCID PMC6005153.
- Bryant D, Bouckaert R, Felsenstein J, Rosenberg NA, RoyChoudhury A. Inferring species trees directly from biallelic genetic markers: bypassing gene trees in a full coalescent analysis. *Molecular Biology and Evolution* 29:1917–1932 (2012). DOI <https://doi.org/10.1093/molbev/mss086>.
