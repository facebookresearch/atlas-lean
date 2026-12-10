# Bursty protein network model

This page defines a reduced stochastic model of a gene regulatory network in which only protein levels are tracked. Proteins decay between random production bursts, and the burst rate of each gene depends on all protein levels through the network.

**Definition.** A gene regulatory network on $n$ genes has protein levels $P = (P_1, \dots, P_n) \in \mathbb{R}_+^n$. Each protein degrades deterministically and is produced in bursts:

$$P_i'(t) = -d_{1,i}\, P_i(t) \quad \text{between bursts}, \qquad P_i \to P_i + \mathcal E(c_i) \quad \text{at rate } k^\theta_{\mathrm{on},i}(P),$$

where $d_{1,i} > 0$ is the protein degradation rate of gene $i$, and $\mathcal E(c_i)$ is an exponential burst size with rate $c_i > 0$ (mean $1/c_i$), drawn independently. The burst-rate functions encode the network $\theta = (\theta_{ij})$, an $n \times n$ matrix whose entry $\theta_{ij}$ encodes the interaction $j \to i$:

$$k^\theta_{\mathrm{on},i}(P) = k_{0,i} + (k_{1,i} - k_{0,i})\,\sigma_i^\theta(P), \qquad \sigma^\theta_i(P) = \Big(1 + \exp\big(-\beta_i - \textstyle\sum_{j} \theta_{ij} P_j\big)\Big)^{-1},$$

with lower and upper burst rates $0 < k_{0,i} < k_{1,i}$, basal activity $\beta_i$ of gene $i$, and $\partial k^\theta_{\mathrm{on},i}/\partial P_j$ having the sign of $\theta_{ij}$ (activation or repression $j \to i$). This is a piecewise-deterministic Markov process obtained from a two-stage mRNA–protein bursting model when mRNA degradation is much faster than protein degradation.

## Sources

- E. Ventre, "Reverse engineering of a mechanistic model of gene expression using metastability and temporal dynamics", *In Silico Biology* 14(3–4) (2021) 89–113. Section 2, Eqs. (2) and (3). <https://doi.org/10.3233/isb-210226>. PMCID: PMC8842760.
