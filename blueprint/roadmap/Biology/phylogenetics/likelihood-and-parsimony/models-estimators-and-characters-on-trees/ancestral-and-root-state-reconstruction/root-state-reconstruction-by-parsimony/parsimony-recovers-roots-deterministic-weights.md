# Parsimony recovers roots: deterministic weights

This page asks when maximum parsimony recovers the root state better than random guessing, uniformly over all cutsets. Parsimony is applied to the states observed on a cutset of the infinite complete binary tree. The states follow a two-state symmetric substitution process whose edge weights are non-random and may differ from edge to edge.

**Setting.** Let $T$ be the infinite complete binary tree rooted at $\rho$, with edge weights $\theta_z \in [0,1]$ indexed by the lower endpoint $z$ of each edge. Write $z \le x$ when $z$ is $x$ or an ancestor of $x$. So a product over $\rho \ne z \le x$ runs over the vertices other than $\rho$ on the path from $\rho$ to $x$. Under the **Cavender–Farris–Neyman model**, $\sigma_\rho$ is uniform on $\{0,1\}$. Recursively, a child copies its parent's state with probability $\theta_z$ and is otherwise resampled uniformly, so the substitution probability on edge $z$ is $p_z = (1-\theta_z)/2$. A **cutset** $\pi$ is a minimal finite vertex set meeting every infinite path from $\rho$. Given the states on $\pi$, the [Fitch recursion](../../../small-parsimony-problem/fitch-set-eq.md) produces the maximum parsimony root estimate $\hat\sigma_\rho$ (uniform tie-breaking). Its **reconstruction accuracy** is $\mathrm{RA}^\pi = \mathbb P[\hat\sigma_\rho = \sigma_\rho]$. The infimum $\inf_\pi$ is taken over all cutsets of $T$. Parsimony is said to reconstruct the root if $\inf_\pi \mathrm{RA}^\pi > 1/2$. In the branching condition below, $\kappa$ ranges over positive reals. The number $p_*$ is a constant that bounds the substitution probabilities.

**Theorem.** Suppose $\theta_* := \inf_z \theta_z > 0$ and
$$\sup\Big\{\kappa > 0 : \inf_{\pi} \sum_{x \in \pi} \prod_{\rho \ne z \le x} \kappa^{-1}\theta_z > 0\Big\} > \frac{3}{2}.$$
Then $\inf_\pi \mathrm{RA}^\pi > 1/2$. In particular (Corollary 1), if $p_z \le p_* < 1/8$ for every edge, parsimony reconstructs the root.

## Depends on

- [Fitch's root set is the set of optimal root states](../../../small-parsimony-problem/fitch-set-eq.md)

## Proof depends on

None.

## Expansion

The left side of the branching condition is a weighted branching number of the tree. For constant weights $\theta$ it equals $2\theta$, so the condition becomes $\theta > 3/4$, i.e. $p < 1/8$, which is the classical threshold for parsimony on the homogeneous binary tree; the theorem says that the same threshold, read as a weighted branching number, controls heterogeneous trees. The proof tracks two quantities along the Fitch recursion: the bias $G_z$ of the Fitch set toward the true state and a second recursively defined quantity $F_z \in [-1/2, 1]$ (Proposition 1). A cutset expansion of $G_\rho$ through products of factors $\frac{4 - F_{s(z)}}{6}\theta_z$ (Lemma 1) turns the problem into a branching-number estimate, with $\frac{2}{3}$ coming from the regime where $F$ is near zero.

## Sources

- Sebastien Roch and Kun-Chieh Wang, "Sufficient condition for root reconstruction by parsimony on binary trees with general weights", arXiv:1708.02524 (2017), Theorem 1 and Corollary 1, <https://doi.org/10.48550/arXiv.1708.02524>. Published version: Electronic Communications in Probability 26 (2021) 1–13, <https://doi.org/10.1214/21-ecp423>.
