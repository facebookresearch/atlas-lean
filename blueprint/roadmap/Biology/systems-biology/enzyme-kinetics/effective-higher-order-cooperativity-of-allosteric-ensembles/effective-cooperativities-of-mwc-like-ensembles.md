# Effective cooperativities of MWC-like ensembles

This page asks which effective higher-order cooperativities an MWC-like conformational ensemble produces. In such an ensemble, no conformation has intrinsic cooperativity and all sites are identical within each conformation, but the number of conformations is arbitrary.

**Setting.** A target molecule has binding sites $1, \dots, n$ and conformations $c_1, \dots, c_N$. For a set $S$ of sites, $\#S$ is the number of sites in $S$. In conformation $c_k$, let $K_{c_k, i, S}$ be the association constant for ligand binding at site $i \notin S$ when exactly the sites in $S$ are bound; $K_{c_k, i, \emptyset}$ is the bare association constant of site $i$. The system is at thermodynamic equilibrium; let $\Pr_{c_k}$ be the equilibrium probability of conformation $c_k$ among empty (unbound) conformations and $\langle X(c_k) \rangle = \sum_{k} X(c_k)\Pr_{c_k}$ for any quantity $X(c_k)$ that depends on the conformation. Let $\mu_S(c_k)$ be the product of equilibrium labels (association constants) along any binding path from the empty state to binding pattern $S$ within conformation $c_k$. Coarse-graining over conformations at equilibrium gives the effective HOCs
$$\omega^\phi_{i,S} = \frac{\langle K_{c_k, i, S}\, \mu_S(c_k) \rangle}{\langle K_{c_k, i, \emptyset}\rangle\, \langle \mu_S(c_k) \rangle}.$$

**Notation.** When $\omega^\phi_{i,S}$ depends on $S$ only through $s = \#S$, write $\omega^{\phi}_{s}$ for its value. So $\omega^{\phi}_0, \omega^{\phi}_1, \omega^{\phi}_2, \dots, \omega^{\phi}_{n-1}$ are the effective HOCs of orders $0, 1, 2, \dots, n-1$. When every site in conformation $c_k$ has the same bare constant $K_{c_k}$, write $\langle K_{c_k}^{\,s} \rangle = \sum_k K_{c_k}^{\,s}\Pr_{c_k}$ for its $s$-th moment, so that $\langle K_{c_k}^2\rangle$ and $\langle K_{c_k}\rangle^2$ are the second moment and the squared mean.

**Proposition (MWC-like ensembles).** Suppose there is no intrinsic cooperativity ($K_{c_k, i, S} = K_{c_k, i, \emptyset}$) and the sites are identical in each conformation ($K_{c_k, i, \emptyset} = K_{c_k}$), with any number $N$ of conformations. Then $\omega^\phi_{i,S}$ depends only on $s = \#S$ and
$$\omega^{\phi}_{s} = \frac{\langle K_{c_k}^{\,s+1} \rangle}{\langle K_{c_k} \rangle \langle K_{c_k}^{\,s} \rangle}, \qquad s = 0, 1, \dots, n-1 .$$
In particular the effective pairwise cooperativity is $\omega^{\phi}_1 = \langle K_{c_k}^2\rangle / \langle K_{c_k}\rangle^2$, and if $K_{c_k}$ is not constant over conformations,
$$1 < \omega^{\phi}_1 < \omega^{\phi}_2 < \cdots < \omega^{\phi}_{n-1}.$$
MWC-like ensembles thus produce only positive effective cooperativity, increasing with order; negative effective HOCs require non-identical sites.

## Expansion

With independent identical sites, $\mu_S(c_k) = K_{c_k}^{\#S}$, and substituting into the general formula gives the moment ratio. Writing $M_s = \langle K^s\rangle$ for moments of a non-degenerate positive random variable, log-convexity of $s \mapsto M_s$ (Hölder or Cauchy–Schwarz: $M_s^2 < M_{s-1}M_{s+1}$) means $M_{s+1}/M_s$ is strictly increasing in $s$, so $\omega^\phi_s = (M_{s+1}/M_s)/M_1$ is strictly increasing with $\omega^\phi_0 = 1$.

## Sources

- J. W. Biddle, R. Martinez-Corral, F. Wong, J. Gunawardena, "Allosteric conformational ensembles have unlimited capacity for integrating information", eLife 10 (2021) e65498, Results, Eqs. 19–20, <https://doi.org/10.7554/eLife.65498> (PMC8189718).
- J. Monod, J. Wyman, J.-P. Changeux, "On the nature of allosteric transitions: a plausible model", Journal of Molecular Biology 12 (1965) 88–118, <https://doi.org/10.1016/S0022-2836(65)80285-6>.
