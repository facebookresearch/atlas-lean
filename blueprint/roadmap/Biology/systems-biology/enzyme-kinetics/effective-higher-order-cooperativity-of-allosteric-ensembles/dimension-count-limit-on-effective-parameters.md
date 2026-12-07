# Dimension-count limit on effective parameters

This page asks how many conformations an allosteric ensemble without intrinsic cooperativity needs before its effective association constants and effective higher-order cooperativities can take any values, by counting its free parameters.

**Setting.** A target molecule has binding sites $1, \dots, n$ and conformations $c_1, \dots, c_N$. In conformation $c_k$, let $K_{c_k, i, S}$ be the association constant for ligand binding at site $i \notin S$ when exactly the sites in $S$ are bound; $K_{c_k, i, \emptyset}$ is the bare association constant of site $i$. There is no intrinsic cooperativity when $K_{c_k, i, S} = K_{c_k, i, \emptyset}$ for all $k$, $i$ and $S$. The system is at thermodynamic equilibrium. The conformational equilibrium labels are the equilibrium labels of the transitions between empty (unbound) conformations; $N - 1$ of them are independent, and they fix the equilibrium probability $\Pr_{c_k}$ of conformation $c_k$ among empty conformations. Write $\langle X(c_k) \rangle = \sum_{k} X(c_k)\Pr_{c_k}$, and let $\mu_S(c_k)$ be the product of equilibrium labels (association constants) along any binding path from the empty state to binding pattern $S$ within conformation $c_k$. Coarse-graining over conformations at equilibrium gives the effective HOCs
$$\omega^\phi_{i,S} = \frac{\langle K_{c_k, i, S}\, \mu_S(c_k) \rangle}{\langle K_{c_k, i, \emptyset}\rangle\, \langle \mu_S(c_k) \rangle}$$
and the effective bare constants $K^\phi_{i,\emptyset} = \langle K_{c_k, i, \emptyset}\rangle$ for $i = 1, \dots, n$. For a non-empty set $S$, $\min S$ is its smallest site, and the independent effective HOCs are the $\omega^\phi_{i,S}$ with $S$ non-empty and $i < \min S$. The $n$ constants $K^\phi_{i,\emptyset}$ and the independent $\omega^\phi_{i,S}$ are the $2^n - 1$ effective parameters.

**Proposition.** An ensemble with $N$ conformations and no intrinsic cooperativity has $nN + N - 1$ free parameters ($n$ bare constants per conformation and $N-1$ conformational equilibrium labels), so by a dimension count its $2^n - 1$ effective parameters (the $K^\phi_{i,\emptyset}$ and the independent $\omega^\phi_{i,S}$) cannot take arbitrary values when $nN + N - 1 < 2^n - 1$.

Biddle et al. print this inequality as $n(N-1) < 2^n - 1$, which undercounts the parameters just listed: for $n = N = 2$ every target in $(0, \infty)^3$ is attained exactly by two conformations with independent sites.

## Sources

- J. W. Biddle, R. Martinez-Corral, F. Wong, J. Gunawardena, "Allosteric conformational ensembles have unlimited capacity for integrating information", eLife 10 (2021) e65498, Results, paragraph introducing the flexibility theorem, <https://doi.org/10.7554/eLife.65498> (PMC8189718).
