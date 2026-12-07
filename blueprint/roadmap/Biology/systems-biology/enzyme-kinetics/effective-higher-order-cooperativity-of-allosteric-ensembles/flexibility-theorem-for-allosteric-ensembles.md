# Flexibility theorem for allosteric ensembles

This page asks whether a conformational ensemble with no intrinsic cooperativity in any conformation can realise any chosen pattern of effective bare association constants and effective higher-order cooperativities, to any required accuracy.

**Setting.** A target molecule has binding sites $1, \dots, n$ and conformations $c_1, \dots, c_N$. In conformation $c_k$, let $K_{c_k, i, S}$ be the association constant for ligand binding at site $i \notin S$ when exactly the sites in $S$ are bound; $K_{c_k, i, \emptyset}$ is the bare association constant of site $i$. There is no intrinsic cooperativity in a conformation when $K_{c_k, i, S} = K_{c_k, i, \emptyset}$ for all $i$ and $S$. The system is at thermodynamic equilibrium; let $\Pr_{c_k}$ be the equilibrium probability (the conformational probability) of conformation $c_k$ among empty (unbound) conformations and $\langle X(c_k) \rangle = \sum_{k} X(c_k)\Pr_{c_k}$. Let $\mu_S(c_k)$ be the product of equilibrium labels (association constants) along any binding path from the empty state to binding pattern $S$ within conformation $c_k$. Coarse-graining over conformations at equilibrium gives the effective association constants and effective HOCs
$$K^{\phi}_{i, S} = \frac{\langle K_{c_k, i, S}\, \mu_S(c_k) \rangle}{\langle \mu_S(c_k) \rangle}, \qquad \omega^\phi_{i,S} = \frac{\langle K_{c_k, i, S}\, \mu_S(c_k) \rangle}{\langle K_{c_k, i, \emptyset}\rangle\, \langle \mu_S(c_k) \rangle}.$$
The effective bare constants are $K^\phi_{i,\emptyset} = \langle K_{c_k, i, \emptyset}\rangle$, the case $S = \emptyset$. For a non-empty set $S$, $\min S$ is its smallest site, and the independent effective HOCs are the $\omega^\phi_{i,S}$ with $S$ non-empty and $i < \min S$. The targets $\beta_i > 0$ ($1 \le i \le n$) are chosen values for the $K^\phi_{i,\emptyset}$.

**Theorem (flexibility).** For any $n$, any positive targets $\beta_i$ for the effective bare constants $K^\phi_{i,\emptyset}$ and any positive targets for the independent effective HOCs $\omega^\phi_{i,S}$ ($i < \min S$), and any accuracy, there is an allosteric ensemble with $2^n$ conformations, no intrinsic cooperativity in any conformation, and suitable conformational probabilities and bare association constants whose effective parameters approximate all targets to that accuracy.

## Expansion

The flexibility construction indexes conformations by subsets $T \subseteq \{1, \dots, n\}$, gives conformation $c_T$ high affinity (by a factor $\varepsilon^{-1}$) at the sites in $T$, and assigns the empty-conformation weights $\lambda_T$ freely (here $\lambda_T$ is the product of equilibrium labels from $c_\emptyset$ to $c_T$ among empty conformations, and $\varepsilon, \delta$ are small positive parameters that set the accuracy); as $\varepsilon, \delta \to 0$ the effective HOCs approach prescribed values, showing that conformational ensembles alone, without pairwise interactions between sites, have unlimited capacity to integrate binding information.

## Sources

- J. W. Biddle, R. Martinez-Corral, F. Wong, J. Gunawardena, "Allosteric conformational ensembles have unlimited capacity for integrating information", eLife 10 (2021) e65498, Materials and methods, Theorem 1 (outlined in Results, Eqs. 21–27, Figures 6–8), <https://doi.org/10.7554/eLife.65498> (PMC8189718).
