# Binned counts under preferential sampling

**Lemma (Karcher et al., Methods, “Phylodynamics with preferential sampling,” paragraph on coincident sampling times).** Partition a fixed sampling window $[0,s_0]$ into disjoint grid bins $I_1,\ldots,I_B$, where $s_0>0$. Let the effective population size be $N_\gamma(t)=\exp(\gamma_j)$ on $I_j$, where $\gamma_j$ is the bin's log population size and $\gamma=(\gamma_1,\ldots,\gamma_B)$. Suppose sampling times form a Poisson process of intensity $\exp(\beta_0)N_\gamma(t)^{\beta_1}$, with real sampling parameters $\beta_0,\beta_1$. If $c_j$ is the observed number of samples in $I_j$, the likelihood of the count vector is

$$\prod_{j=1}^{B}\frac{\exp(-\mu_j)\mu_j^{c_j}}{c_j!},\qquad \mu_j=|I_j|\exp(\beta_0+\beta_1\gamma_j),$$

where $|I_j|$ is the length of the bin within the sampling window. The Poisson counts on disjoint bins are independent, and each mean is the integral of the intensity over its bin.

## Sources

- M. D. Karcher, J. A. Palacios, T. Bedford, M. A. Suchard and V. N. Minin, Quantifying and mitigating the effect of preferential sampling on phylodynamic inference, PLoS Comput. Biol. 12 (2016), e1004789, Methods, “State-of-the-art phylodynamics,” grid approximation immediately before Eq. (1), and “Phylodynamics with preferential sampling,” intensity model and paragraph on coincident sampling times. <https://doi.org/10.1371/journal.pcbi.1004789>
