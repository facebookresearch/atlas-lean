# Parsimony recovers roots: i.i.d. weights

This page asks when maximum parsimony recovers the root state better than random guessing, uniformly over all cutsets. Parsimony is applied to the states observed on a cutset of the infinite complete binary tree. The states follow a two-state symmetric substitution process whose edge weights are drawn independently at random.

**Setting.** Let $T$ be the infinite complete binary tree rooted at $\rho$, with edge weights $\theta_z \in [0,1]$ indexed by the lower endpoint $z$ of each edge. Under the **Cavender–Farris–Neyman model**, $\sigma_\rho$ is uniform on $\{0,1\}$. Recursively, a child copies its parent's state with probability $\theta_z$ and is otherwise resampled uniformly. A **cutset** $\pi$ is a minimal finite vertex set meeting every infinite path from $\rho$. Given the states on $\pi$, the [Fitch recursion](../../../small-parsimony-problem/fitch-set-eq.md) produces the maximum parsimony root estimate $\hat\sigma_\rho$ (uniform tie-breaking). Its **reconstruction accuracy** is $\mathrm{RA}^\pi = \mathbb P[\hat\sigma_\rho = \sigma_\rho]$ for the given weights. The infimum $\inf_\pi$ is taken over all cutsets of $T$. When the weights are random, $\inf_\pi \mathrm{RA}^\pi$ is a random variable, and the probability in the statement below is over the draw of the weights.

**Theorem.** If the $\theta_z$ are i.i.d. from a distribution on $(0,1]$ with mean $\mu > 3/4$, then for every $\delta > 0$ there is $\varepsilon > 0$ with $\inf_\pi \mathrm{RA}^\pi > \frac12(1+\varepsilon)$ with probability at least $1-\delta$.

## Depends on

- [Fitch's root set is the set of optimal root states](../../../small-parsimony-problem/fitch-set-eq.md)

## Proof depends on

None.

## Expansion

In the i.i.d. case, the edges with large weights form a supercritical Galton–Watson subtree whose weighted branching number is $2\tilde q\tilde\mu$ (Lemma 4), so a mean above $3/4$ suffices.

## Sources

- Sebastien Roch and Kun-Chieh Wang, "Sufficient condition for root reconstruction by parsimony on binary trees with general weights", arXiv:1708.02524 (2017), Theorem 2, <https://doi.org/10.48550/arXiv.1708.02524>. Published version: Electronic Communications in Probability 26 (2021) 1–13, <https://doi.org/10.1214/21-ecp423>.
