# Nonparametric identifiability of finite-state hidden Markov models

A stationary finite-state hidden Markov model with positive stationary mass at every state, full-rank transitions and linearly independent emission laws is identified, up to relabelling, from the joint law of three consecutive observations, without any parametric form for the emissions.

**Theorem (nonparametric identifiability).** Let $(X_n)$ be a stationary Markov chain on $\{1,\dots,K\}$ with transition matrix $Q$ of full rank $K$ and stationary law $\pi$ with $\pi_i>0$, and let $Y_n$ be conditionally independent given $(X_n)$ with $Y_n\mid X_n=i\sim F_i$, where $F_1,\dots,F_K$ are probability measures on a measurable space that are linearly independent. Then the law of $(Y_1,Y_2,Y_3)$ determines $K$, and determines $Q$ and $(F_1,\dots,F_K)$ up to a common permutation of the state labels. Consequently the law of the whole observation process is identified from its three-dimensional marginals.

## Expansion

Writing the joint law of $(Y_1,Y_2,Y_3)$ as a three-way decomposition $\sum_i\pi_i\,F^{(1)}_i\otimes F_i\otimes F^{(3)}_i$, with $F^{(1)}_i$ and $F^{(3)}_i$ mixtures of the $F_j$ through $Q$, linear independence and full rank give three families of linearly independent measures, so Kruskal-type uniqueness of the decomposition applies; $K$ is the rank. A good expansion adds pages for the three-way representation of the HMM marginal, the uniqueness of decompositions with linearly independent factors, and the recovery of $Q$ from the components.

## Depends on

- [Hidden Markov model](../../probabilistic-graphical-models/hidden-markov-models/hmm.md)
- [Generic identifiability of latent structure models via Kruskal's theorem](../../../../Probability/statistical-estimation/likelihood-fisher-information-and-efficiency/likelihood-and-maximum-likelihood-estimators/hidden-markov-and-latent-structure-models/generic-identifiable-fixed-proportions.md)

## Proof depends on

- [Hidden Markov model](../../probabilistic-graphical-models/hidden-markov-models/hmm.md)
- [Generic identifiability of latent structure models via Kruskal's theorem](../../../../Probability/statistical-estimation/likelihood-fisher-information-and-efficiency/likelihood-and-maximum-likelihood-estimators/hidden-markov-and-latent-structure-models/generic-identifiable-fixed-proportions.md)

## Sources

- E. Gassiat, A. Cleynen, S. Robin, *Inference in finite state space non parametric hidden Markov models and applications*, Statistics and Computing 26(1-2):61-71, 2016. Theorem 1 (identifiability). <https://doi.org/10.1007/s11222-014-9523-8>
- G. Alexandrovich, H. Holzmann, A. Leister, *Nonparametric identification and maximum likelihood estimation for hidden Markov models*, Biometrika 103(2):423-434, 2016. Section 2 (identification theorem). <https://doi.org/10.1093/biomet/asw001>
