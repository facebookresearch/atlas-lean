# Dawid-Lauritzen strong hyper Markov laws and conjugate priors for decomposable models

On a decomposable graph, consistent laws on the parameters of the cliques combine uniquely into a hyper Markov prior; the hyper Dirichlet and, for centered Gaussian models, the hyper inverse Wishart laws are strong hyper Markov and conjugate for complete data.

**Theorem (Dawid–Lauritzen hyper Markov laws).** Let $G$ be a decomposable graph on a finite set $V$ with cliques $C_1,\dots,C_k$ in a perfect ordering and separators $S_2,\dots,S_k$. Let $\mathcal M(G)$ be either the set of laws on $\prod_v\mathcal X_v$ (finite $\mathcal X_v$) that are Markov to $G$, or the set of centered Gaussian laws $N(0,\Sigma)$ on $\mathbb R^V$ with $\Sigma$ positive definite that are Markov to $G$. A law $\mathcal L$ of a random element $\theta\in\mathcal M(G)$ is *hyper Markov* if for every decomposition $(A,B)$ of $G$ the margins $\theta_A$ and $\theta_B$ are conditionally independent given $\theta_{A\cap B}$, and *strong hyper Markov* if the conditional $\theta_{B\mid A}$ is independent of the margin $\theta_A$.

1. (Hyper Markov combination.) If laws $\mathcal L_i$ of the clique margins $\theta_{C_i}$ are pairwise consistent, i.e. induce the same law of $\theta_S$ on every separator, there is a unique hyper Markov law on $\mathcal M(G)$ with clique margins $\mathcal L_i$.
2. (Conjugate families.) Combining consistent Dirichlet laws on the clique probability tables gives the hyper Dirichlet law; combining consistent inverse Wishart laws on the clique covariance matrices of the centered Gaussian model gives the hyper inverse Wishart law; both are strong hyper Markov.
3. (Posterior.) For $n$ i.i.d. complete observations from $\theta\in\mathcal M(G)$, the posterior of a hyper Dirichlet prior is hyper Dirichlet with clique pseudo-counts increased by the clique counts, and in the centered Gaussian model the posterior of a hyper inverse Wishart prior is hyper inverse Wishart with clique scale matrices increased by the clique blocks of $\sum_ix^{(i)}x^{(i)\top}$ and degrees of freedom increased by $n$; both posteriors are again strong hyper Markov.

With an unknown mean, an inverse Wishart law on the covariance alone does not specify a prior on the Gaussian law, and the displayed update does not apply.

## Expansion

Two gluing steps must be distinguished. For each fixed parameter, the clique-separator factorization glues consistent clique distributions into the unique distribution Markov to $G$ with those margins, so $\theta$ is a function of its clique margins $(\theta_{C_1},\dots,\theta_{C_k})$. A law of the random parameter is then determined by the joint law of these margins, not by their individual laws: the hyper Markov combination couples them along a perfect ordering so that, at each step, the new clique margin is conditionally independent of the earlier ones given the separator margin, which gives existence and uniqueness among hyper Markov laws (for two isolated vertices, independent and perfectly correlated couplings of clique parameters have the same clique laws, and only the independent one is hyper Markov). For the Dirichlet and centered Wishart cases, the likelihood factorizes as a ratio of clique and separator likelihoods; conjugacy clique by clique together with consistency on separators shows the posterior is of the same form. A good expansion adds pages for decompositions and hyper Markov properties, the combination theorem, and the hyper Dirichlet and hyper inverse Wishart families with their updates.

## Depends on

- [Gibbs factorization](../markov-random-fields-gibbs-factorization-and-the/gibbs-factorization.md)
- [Clique-separator factorization of laws Markov to a decomposable graph](clique-separator-factorization-on-decomposable-graphs.md)
- [A graph has a junction tree of its maximal cliques if and only if it is chordal](junction-trees-exist-exactly-for-chordal-graphs.md)

## Proof depends on

- [Gibbs factorization](../markov-random-fields-gibbs-factorization-and-the/gibbs-factorization.md)
- [Clique-separator factorization of laws Markov to a decomposable graph](clique-separator-factorization-on-decomposable-graphs.md)
- [A graph has a junction tree of its maximal cliques if and only if it is chordal](junction-trees-exist-exactly-for-chordal-graphs.md)

## Sources

- A. P. Dawid, S. L. Lauritzen, *Hyper Markov laws in the statistical analysis of decomposable graphical models*, The Annals of Statistics 21(3):1272-1317, 1993. Sections 3-7 (hyper Markov laws, hyper Dirichlet and hyper inverse Wishart). <https://doi.org/10.1214/aos/1176349260>
