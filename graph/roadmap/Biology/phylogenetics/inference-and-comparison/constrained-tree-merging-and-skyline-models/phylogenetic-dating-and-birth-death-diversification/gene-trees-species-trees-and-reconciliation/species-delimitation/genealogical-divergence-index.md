# Genealogical divergence index

The genealogical divergence index rescales the probability $P_1$ of a gene-tree topology by $\mathrm{gdi} = (3P_1 - 1)/2$, so that the values $1/3$ and $1$ of $P_1$ become $0$ and $1$.

For a real number $P_1$, the *genealogical divergence index* is

$$\mathrm{gdi}(P_1) = \frac{3P_1 - 1}{2} \qquad \text{(Eq. 6)}.$$

In its intended use there are two populations $A$ and $B$ that split at time $\tau_{AB}$ from a common ancestor, and $A$ has population size parameter $\theta_A = 4N_A\mu$. Two sequences $a_1, a_2$ are sampled from $A$ and one sequence $b$ from $B$, and $P_1$ is the probability, under the multispecies coalescent and possibly with migration, that $a_1$ and $a_2$ coalesce first, so that the gene tree is $((a_1, a_2), b)$ (Eq. 5).

## Remarks

The [bounds and the no-migration value of the index](gdi-coalescent-spec.md) are stated on their own page. For the probability $P_1$ of any topology event, $P_1 \in [0, 1]$ and $\mathrm{gdi}(P_1) \in [-1/2, 1]$. Without migration,

$$P_1 = 1 - \tfrac{2}{3}\,e^{-2\tau_{AB}/\theta_A}, \qquad \mathrm{gdi}(P_1) = 1 - e^{-2\tau_{AB}/\theta_A} \qquad \text{(Eq. 7)},$$

so $P_1 \in [1/3, 1]$ and $\mathrm{gdi}(P_1) \in [0, 1]$. Here $e^{-2\tau_{AB}/\theta_A}$ is the probability that $a_1$ and $a_2$ do not coalesce in $A$ before reaching the split.

The source's claims beyond the statement above. Leaché, Zhu, Rannala and Yang report the heuristic of Jackson et al. ("The gdi Heuristic for Species Identification"): Jackson et al. "suggested the rule of thumb that gdi values [$< 0.2$] suggest a single species and gdi values [$> 0.7$] suggest distinct species, while gdi values within the range indicate ambiguous delimitation. The limits of 0.2 and 0.7 for gdi correspond to 0.47 and 0.8 for [$P_1$], and in the case of no migration, to 0.22 and 1.20 for the population divergence in coalescent units". They also compute $P_1$ with migration analytically ("Heuristic Species Delimitation"): "the genealogical process of coalescent and migration when one traces the history of the sample backwards in time can be described by a Markov chain with 21 states."

## Expansion

Without migration, $a_1$ and $a_2$ coalesce in $A$ before $\tau_{AB}$ with probability $1 - e^{-2\tau_{AB}/\theta_A}$, since two lineages coalesce at rate $2/\theta_A$ in mutational time units; this always yields $((a_1,a_2),b)$. Otherwise all three lineages enter the ancestral population, where each of the three topologies is equally likely, contributing $\tfrac13 e^{-2\tau_{AB}/\theta_A}$. Adding gives $P_1$, and the rescaling gives $\mathrm{gdi}$. The source shows that Bayesian model selection under the multispecies coalescent prefers the two-species model asymptotically in the number of loci whenever populations are partially isolated, even with substantial gene flow, so it delimits structure rather than species; the gdi is one proposed heuristic for deciding when divergence is large enough to call two species.

## Sources

- A. D. Leaché, T. Zhu, B. Rannala, Z. Yang, "The spectre of too many species", Systematic Biology 68(1) (2019) 168–181, section "Heuristic Species Delimitation", Eqs. 5–7 and Table 1, <https://doi.org/10.1093/sysbio/syy051> (PMC6292489).
- N. D. Jackson, B. C. Carstens, A. E. Morales, B. C. O'Meara, "Species delimitation with gene flow", Systematic Biology 66 (2017) 799–812.
