# Genealogical divergence index

The genealogical divergence index rescales the probability $P_1$ of a gene-tree topology by $\mathrm{gdi} = (3P_1 - 1)/2$, so that the values $1/3$ and $1$ of $P_1$ become $0$ and $1$.

For a real number $P_1$, the *genealogical divergence index* is

$$\mathrm{gdi}(P_1) = \frac{3P_1 - 1}{2} \qquad \text{(Eq. 6)}.$$

In its intended use there are two populations $A$ and $B$ that split at time $\tau_{AB}$ from a common ancestor, and $A$ has population size parameter $\theta_A = 4N_A\mu$. Two sequences $a_1, a_2$ are sampled from $A$ and one sequence $b$ from $B$, and $P_1$ is the probability, under the multispecies coalescent and possibly with migration, that $a_1$ and $a_2$ coalesce first, so that the gene tree is $((a_1, a_2), b)$ (Eq. 5).

## Remarks

The [bounds and the no-migration value of the index](gdi-coalescent-spec.md) are stated on their own page. For the probability $P_1$ of any topology event, $P_1 \in [0, 1]$ and $\mathrm{gdi}(P_1) \in [-1/2, 1]$. Without migration, let $\tau_{AB} \ge 0$ be in expected mutations per site and $\theta_A > 0$, and, given that $a_1$ and $a_2$ reach the split without coalescing, let the first pair to coalesce in the ancestral population be uniform among the three pairs. Then

$$P_1 = 1 - \tfrac{2}{3}\,e^{-2\tau_{AB}/\theta_A}, \qquad \mathrm{gdi}(P_1) = 1 - e^{-2\tau_{AB}/\theta_A} \qquad \text{(Eq. 7)},$$

so $P_1 \in [1/3, 1]$ and $\mathrm{gdi}(P_1) \in [0, 1]$. Here $e^{-2\tau_{AB}/\theta_A}$ is the probability that $a_1$ and $a_2$ do not coalesce in $A$ before reaching the split.

The source's claims beyond the statement above. Leaché, Zhu, Rannala and Yang (section "The gdi Heuristic for Species Identification") report the rule of thumb of Jackson et al.: a value of gdi below $0.2$ suggests one species, a value above $0.7$ suggests two, and values in between are ambiguous. The two limits correspond to $P_1 = 7/15 \approx 0.47$ and $P_1 = 0.8$, and without migration to divergence times of about $0.22$ and $1.20$ in coalescent units. With migration they compute $P_1$ from a Markov chain with 21 states that follows the sample backwards in time (section "Heuristic Species Delimitation").

## Expansion

Without migration, with the hypotheses above, $a_1$ and $a_2$ coalesce in $A$ before $\tau_{AB}$ with probability $1 - e^{-2\tau_{AB}/\theta_A}$, since two lineages coalesce at rate $2/\theta_A$ when time is measured in expected mutations per site; this always yields $((a_1,a_2),b)$. Otherwise all three lineages enter the ancestral population. Given that, the first pair to coalesce there is uniform among the three pairs, so each of the three topologies is equally likely, contributing $\tfrac13 e^{-2\tau_{AB}/\theta_A}$. Adding gives $P_1$, and the rescaling gives $\mathrm{gdi}$. The source shows that Bayesian model selection under the multispecies coalescent prefers the two-species model asymptotically in the number of loci whenever populations are partially isolated, even with substantial gene flow, so it delimits structure rather than species; the gdi is one proposed heuristic for deciding when divergence is large enough to call two species.

## Sources

- A. D. Leaché, T. Zhu, B. Rannala, Z. Yang, "The spectre of too many species", Systematic Biology 68(1) (2019) 168–181, section "Heuristic Species Delimitation", Eqs. 5–7 and Table 1, <https://doi.org/10.1093/sysbio/syy051> (PMC6292489).
- N. D. Jackson, B. C. Carstens, A. E. Morales, B. C. O'Meara, "Species delimitation with gene flow", Systematic Biology 66 (2017) 799–812.
