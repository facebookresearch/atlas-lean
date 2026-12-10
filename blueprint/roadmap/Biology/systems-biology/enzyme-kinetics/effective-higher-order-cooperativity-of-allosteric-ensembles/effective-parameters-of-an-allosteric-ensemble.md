# Effective parameters of an allosteric ensemble

This page defines the effective association constants and effective higher-order cooperativities (HOCs) that a target molecule with several conformations shows when its conformations are coarse-grained, at thermodynamic equilibrium, into one effective conformation.

**Setting.** A target molecule has binding sites $1, \dots, n$ and conformations $c_1, \dots, c_N$. For a set $S$ of sites, $\#S$ is the number of sites in $S$. In conformation $c_k$, let $K_{c_k, i, S}$ be the association constant for ligand binding at site $i \notin S$ when exactly the sites in $S$ are bound, and $\omega_{c_k, i, S} = K_{c_k, i, S}/K_{c_k, i, \emptyset}$ the intrinsic higher-order cooperativity (HOC) of order $\#S$. The system is at thermodynamic equilibrium; let $\Pr_{c_k}$ be the equilibrium probability of conformation $c_k$ among empty (unbound) conformations and $\langle X(c_k) \rangle = \sum_{k} X(c_k)\Pr_{c_k}$ for any quantity $X(c_k)$ that depends on the conformation. Let $\mu_S(c_k)$ be the product of equilibrium labels (association constants) along any binding path from the empty state to binding pattern $S$ within conformation $c_k$.

**Definition.** Coarse-graining over conformations at equilibrium gives a single-conformation binding graph with effective association constants and effective HOCs
$$K^{\phi}_{i, S} = \frac{\langle K_{c_k, i, S}\, \mu_S(c_k) \rangle}{\langle \mu_S(c_k) \rangle}, \qquad \omega^{\phi}_{i, S} = \frac{\langle K_{c_k, i, S}\, \mu_S(c_k) \rangle}{\langle K_{c_k, i, \emptyset}\rangle\, \langle \mu_S(c_k) \rangle}.$$
These do not depend on ligand concentration, satisfy $\omega^\phi_{i,\emptyset} = 1$, and reduce to the intrinsic HOC when $N = 1$.

## Sources

- J. W. Biddle, R. Martinez-Corral, F. Wong, J. Gunawardena, "Allosteric conformational ensembles have unlimited capacity for integrating information", eLife 10 (2021) e65498, Results, Eq. 18, and Materials and methods, Eqs. 48–49, <https://doi.org/10.7554/eLife.65498> (PMC8189718).
