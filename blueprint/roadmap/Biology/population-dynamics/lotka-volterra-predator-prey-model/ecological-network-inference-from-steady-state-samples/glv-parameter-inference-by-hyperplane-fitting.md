# GLV parameter inference by hyperplane fitting

When each taxon's per-capita growth rate is an affine function of the abundances, as in the generalized Lotka–Volterra (GLV) model, how far do steady-state abundance samples determine the interaction strengths and the intrinsic growth rate of a taxon? This page answers that question one taxon at a time.

**Model.** Abundances $x = (x_1, \dots, x_N) \in \mathbb R_{\ge 0}^N$ of $N$ taxa follow

$$\dot x_i = x_i\, f_i(x), \qquad i = 1, \dots, N,$$

with no immigration. A steady-state sample is a non-trivial equilibrium $x^I$ whose set of present taxa is $I \subseteq \{1, \dots, N\}$, so $f_i(x^I) = 0$ for every $i \in I$. Let $\mathcal I_i$ be the collection of observed samples containing taxon $i$. In the generalized Lotka–Volterra case $f_i(x) = r_i + \sum_{j} a_{ij} x_j$, where $r_i$ is the intrinsic growth rate of taxon $i$ and $a_{ij}$ is the strength of the effect of taxon $j$ on the growth of taxon $i$ ($a_{ii}$ is the self-interaction); write $a_i = (a_{i1}, \dots, a_{iN})$ for the $i$-th row of interaction coefficients, assumed nonzero. Samples $x^{I_1}, \dots, x^{I_m}$ are affinely independent when the differences $x^{I_k} - x^{I_1}$, $k = 2, \dots, m$, are linearly independent. The unknowns of taxon $i$ are counted up to the common scale factor that the samples cannot see: the $N+1$ coefficients $a_{i1}, \dots, a_{iN}, r_i$ less one, that is, $N$ unknowns. Since the samples in $\mathcal I_i$ lie on one hyperplane, at most $N$ of them are affinely independent, so at least as many affinely independent samples as unknowns means $N$ affinely independent samples, which affinely span that hyperplane.

**Theorem.** If $f_i(x) = r_i + \sum_{j} a_{ij} x_j$ with $a_i \ne 0$, every steady-state sample containing taxon $i$ satisfies
$$r_i + \sum_{j=1}^{N} a_{ij}\, x^I_j = 0, \qquad I \in \mathcal I_i,$$
so these samples lie on a hyperplane in $\mathbb R^N$, whose normal vector is parallel to $a_i$. Given at least as many affinely independent samples in $\mathcal I_i$ as unknowns, the row $(a_{i1}, \dots, a_{iN})$ and growth rate $r_i$ are determined up to a common scale factor $\lambda \ne 0$, fixed by the known value of one nonzero entry (for example the self-interaction $a_{ii}$, another $a_{ij}$, or $r_i$).

The carrying capacity $K_i = -r_i/a_{ii}$ of taxon $i$ in monoculture does not fix the scale factor, since it is unchanged when the row and $r_i$ are multiplied by the same $\lambda \ne 0$. The coefficient of determination $R^2$ of the hyperplane fit (the multiple linear regression of the hyperplane on the samples in $\mathcal I_i$) measures how far the dynamics of taxon $i$ departs from the Lotka–Volterra form.

## Depends on

- [Generalized Lotka–Volterra vector field](../../replicator-and-lotka-volterra-equivalence/lv-field.md)

## Proof depends on

None.

## Expansion

In the Lotka–Volterra case the constraint is linear and exact, so the parameters follow from a regression of zero on the abundances of samples containing taxon $i$; sparsity-promoting regularization, with false-discovery control, is used when samples are fewer than unknowns.

## Sources

- Y. Xiao, M. T. Angulo, J. Friedman, M. K. Waldor, S. T. Weiss, Y.-Y. Liu, "Mapping the ecological networks of microbial communities", Nature Communications (2017), Supplementary Note 5, "A condition for detecting GLV dynamics", Theorem 3. <https://doi.org/10.1038/s41467-017-02090-2> (PMC5725606).
