# Caplin–Dean–Leahy characterization of Shannon attention costs

Caplin, Dean and Leahy give observable conditions for rational inattention with uniformly posterior-separable costs and show that Shannon mutual information is singled out within this class by invariance under compression of states.

**Setting.** $\Omega$ is finite; priors $\mu$ have full support. Data record, for decision problems $A$ and priors $\mu$, state-dependent choice probabilities with revealed posteriors as in the NIAS/NIAC framework. Use the paper's data domain of optimal choice correspondences across menus and priors. Locally invariant posteriors (LIP, Axiom A9) is its local invariance condition on action–posterior pairs as priors and menus vary; it does not require all possible optimal strategies to use the same set of posteriors. A uniformly posterior-separable (UPS) cost has the form

$$
K(Q;\mu)=\sum_\gamma Q(\gamma)T(\gamma)-T(\mu).
$$

**Theorem (Caplin, Dean and Leahy 2022).** (i) Data in the paper's class with a posterior-separable representation and LIP admit a uniformly posterior-separable representation. Conversely, a uniformly posterior-separable representation implies LIP on the paper's regular data domain. (ii) Invariance under Compression is the behavioral condition that distinguishes the Shannon specification within the uniformly posterior-separable class: $T=-\lambda H$ up to an affine function, with $\lambda>0$.

## Depends on

- [Posterior-separable information cost](posterior-separable-cost.md)
- [Mutual-information attention cost](mutual-information-attention-cost.md)
- [Caplin–Dean NIAS and NIAC characterization](caplin-dean-nias-niac.md)

## Proof depends on

- [Caplin–Dean NIAS and NIAC characterization](caplin-dean-nias-niac.md)

## Expansion

- Optimality under a UPS cost is a concavification of the net-value function, which makes the optimal posteriors independent of the prior within their convex hull (LIP).
- Start with a posterior-separable representation, as characterized separately in the paper. Apply LIP to its action–posterior pairs to obtain a single convex $T$ valid across priors.
- Compression invariance forces $T$, up to an affine function, to satisfy the grouping rule of entropy: its value at a posterior is its value at the posterior over the merged states plus the probability-weighted values within the merged groups. This characterizes Shannon entropy up to scale.

## Sources

- [Rationally Inattentive Behavior: Characterizing and Generalizing Shannon Entropy](https://doi.org/10.1086/719276) — Caplin, A., Dean, M. and Leahy, J. (2022), Journal of Political Economy 130, 1676–1715.
