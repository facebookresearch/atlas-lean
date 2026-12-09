# Partial mask coverage scales R0 by (1 − f) + f r_s r_t

This page concerns a mask-structured SEIRD epidemic in a closed, randomly mixing population. It asks how the basic reproduction number changes when only a fraction of the population wears masks that lower both susceptibility and infectiousness.

**Model.** A closed, randomly mixing population of size $N$ follows SEIRD dynamics with compartments susceptible ($S$), exposed ($E$), presymptomatic ($I_P$), asymptomatic or mild ($I_A$), symptomatic ($I_S$), recovered ($R$) and dead ($D$). Each compartment is split into mask wearers and non-wearers. A susceptible wearer has relative susceptibility $r_s \in [0,1]$ and an infectious wearer relative transmissibility $r_t \in [0,1]$ compared with non-wearers; $1 - r_s$ is the mask's *protection* and $1 - r_t$ its *containment*. The force of infection on a susceptible is therefore multiplied by $r_s$ if it wears a mask and each infectious contribution by $r_t$ if the infective wears one. $R_0$ denotes the basic reproduction number of the model when nobody wears a mask, that is, the spectral radius of its next-generation matrix.

**Corollary (partial coverage).** If a fraction $f$ of the population wears masks, independently of infection status, and mixing is proportional, the next-generation matrix between non-wearers and wearers is rank one and

$$R_0(f) = R_0\,\big[(1-f) + f\,r_s r_t\big].$$

## Depends on

- [Basic reproduction number of the next-generation matrix](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)
- [Universal mask adoption multiplies R0 by r_t r_s](universal-mask-adoption-multiplies-r0-by-r-t-r-s.md)

## Proof depends on

- [Basic reproduction number of the next-generation matrix](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Expansion

With wearer status fixed, an infective of status $j \in \{0, 1\}$ (non-wearer, wearer) produces new infections in status $i$ at rate proportional to $R_0\, s_i\, t_j\, N_i/N$, where $s_0 = t_0 = 1$, $s_1 = r_s$, $t_1 = r_t$, $N_1/N = f$. The next-generation matrix $K_{ij} = R_0 s_i (N_i/N)\, t_j$ is the outer product of $a_i = R_0 s_i N_i/N$ and $b_j = t_j$, so $\rho(K) = \sum_i a_i b_i = R_0[(1-f) + f r_s r_t]$; at $f = 1$ this is the universal-adoption factor.

Worby and Chang state only the universal-adoption factor $r_t r_s$. The partial-coverage formula is derived here, by the separable-mixing argument of Diekmann, Heesterbeek and Roberts (§2.2): the next-generation matrix of two host categories with $\beta_{ij} = a_i b_j$ has rank one, so its spectral radius is its trace.

## Sources

- C. J. Worby and H.-H. Chang, "Face mask use in the general population and optimal resource allocation during the COVID-19 pandemic", Nature Communications 11 (2020) 4049, Methods ("Compartmental models"), for the mask-structured model, and Results ("Universal face covering in public can further reduce cases"), for the universal-adoption factor $r_t r_s$, <https://doi.org/10.1038/s41467-020-17922-x> (PMC7426871).
- O. Diekmann, J. A. P. Heesterbeek and M. G. Roberts, "The construction of next-generation matrices for compartmental epidemic models", Journal of the Royal Society Interface 7 (2010), 873–885, §2.2 ("An SEI model with two host categories"): for two host categories with separable mixing, $\beta_{ij} = a_i b_j$, the next-generation matrix has $\det \mathbf K = 0$, hence $\mathcal R_0 = \operatorname{trace} \mathbf K$, <https://doi.org/10.1098/rsif.2009.0386> (PMC2871801).
