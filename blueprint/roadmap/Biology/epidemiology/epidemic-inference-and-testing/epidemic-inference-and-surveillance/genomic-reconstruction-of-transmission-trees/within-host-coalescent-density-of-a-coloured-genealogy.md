# Within-host coalescent density of a coloured genealogy

Let $T$ be a fully observed transmission tree on $n$ hosts: a root host, an infector for every other host, infection ages $r_i$ and removal ages $s_i < r_i$ (ages increase into the past), each transmission from host $i$ dated strictly between $s_i$ and $r_i$, and for each host $i$ the list of the hosts it infected, ordered by infection age. Host $i$ contributes $n_i$ dated leaves: the genome sampled at its removal age $s_i$ and one leaf at the date of each transmission from $i$, in increasing age.

**Attachment coordinates.** The genealogy $G_i$ within host $i$ is recorded by one coordinate $(k_j, t_j)$ for each transmission leaf $j$: inserting the leaves in increasing age into a partial genealogy that starts from the single edge $(s_i, r_i)$, leaf $j$ with date $d_j$ is attached at age $t_j$ to the $k_j$-th edge $(a, b)$ of the current partial genealogy, which is replaced by the edges $(a, t_j)$, $(t_j, b)$ and $(d_j, t_j)$. The coordinates are *admissible* when every $k_j$ indexes an existing edge and $\max(d_j, a) < t_j < b$. The reference measure on the coordinates of host $i$ is the product over its leaves of counting measure on edge indices times Lebesgue measure on attachment ages, and the reference measure on a coloured genealogy $G = (G_1, \dots, G_n)$ is the product over hosts.

**Statement.** Let $N_e > 0$ and $g > 0$, and let $S(x)$ be the probability that $N_e g$ times the two-lineage holding time of [Kingman's coalescent](../../../../coalescent-theory/kingman-coalescent-and-genealogies/kingman-s-coalescent-and-watterson-s-estimator/kingman-times.md) exceeds $x$. When leaf $j$ is added, let $A_j$ be the total branch length of the partial genealogy available to it between its date and its attachment age, and $B_j$ the total branch length available between its date and $r_i$. For each host $i$ there is a probability measure $P_i$ on its attachment coordinates whose density with respect to the reference measure is $0$ off admissible coordinates and, on them,

$$\prod_{j=2}^{n_i} \frac{\dfrac{1}{N_e g}\, S(A_j)}{1 - S(B_j)},$$

and the product measure $P_1 \otimes \cdots \otimes P_n$ has density, with respect to the product reference measure, $0$ unless every $G_i$ is admissible and otherwise

$$p(G \mid T, N_e g) \;=\; \prod_{i=1}^{n} \prod_{j=2}^{n_i} \frac{\dfrac{1}{N_e g}\, e^{-A_j/(N_e g)}}{1 - e^{-B_j/(N_e g)}}.$$

## Remarks

The source's claims beyond the statement above. Didelot, Gardy and Colijn (2014), Materials and Methods, "Bayesian Decomposition": "The posterior distribution of interest is therefore […] (1) The last three terms represent the prior distribution of the parameters β, γ, and N_e g, which we take to be exponential(1)". Results, "Within-Host Diversity Affects Placement of Transmission Events on a Phylogenetic Tree": "If the effective population size within hosts is […], then within-host diversity is zero, and transmission events coincide exactly with coalescent events of the phylogeny".

## Sources

- X. Didelot, J. Gardy, C. Colijn, "Bayesian inference of infectious disease transmission from whole-genome sequence data", *Molecular Biology and Evolution* 31(7) (2014) 1869–1879, Materials and Methods, "Model for the Genealogical Process within Hosts" and "Bayesian Decomposition", Equations (1)–(3); Results, "Within-Host Diversity Affects Placement of Transmission Events on a Phylogenetic Tree", <https://doi.org/10.1093/molbev/msu121> (PMC4069612).
