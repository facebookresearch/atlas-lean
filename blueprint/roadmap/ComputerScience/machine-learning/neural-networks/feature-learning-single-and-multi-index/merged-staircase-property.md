# Merged-staircase property for sparse multi-index functions

A sparse Boolean function $h : \{\pm 1\}^P \to \mathbb{R}$ satisfies the merged-staircase property (MSP) if its nonzero Fourier subsets can be ordered so that each new monomial introduces at most one previously unseen variable.

Let $P \ge 1$ and let $h : \{\pm 1\}^P \to \mathbb{R}$ have Fourier–Walsh expansion $h(z) = \sum_{S \subseteq [P]} \hat{h}(S) \chi_S(z)$ with nonzero support $\mathcal{S}(h) = \{S \subseteq [P] : \hat{h}(S) \ne 0\}$ (assuming $\mathcal{S}(h) \setminus \{\emptyset\} \ne \emptyset$). The function $h$ satisfies the **merged-staircase property (MSP)** if there exists an ordering $S_1, S_2, \dots, S_m$ of the nonempty sets in $\mathcal{S}(h)$ such that for every $1 \le i \le m$,

$$
\left|S_i \setminus \bigcup_{j=1}^{i-1} S_j\right| \le 1
$$

(with the empty union for $i = 1$, forcing $|S_1| = 1$). Equivalently, the iterative set-growing process starting from $V_0 = \emptyset$ and adding at step $t$ every coordinate $v \in [P]$ belonging to some $S \in \mathcal{S}(h)$ with $|S \setminus V_{t-1}| \le 1$ eventually discovers every coordinate in $\bigcup_{S \in \mathcal{S}(h)} S$.

For instance, $h(z) = z_1 + z_1 z_2 + z_1 z_2 z_3$ and $h(z) = z_1 + z_2 + z_1 z_2 z_3$ both satisfy MSP, whereas $z_1 z_2$ and $k$-parities $\prod_{j=1}^k z_j$ ($k \ge 2$) violate MSP.

## Depends on

- [Multi-index target models and Fourier–Hermite expansions](multi-index-model-and-boolean-fourier-expansion.md)

## Proof depends on

- [Multi-index target models and Fourier–Hermite expansions](multi-index-model-and-boolean-fourier-expansion.md)

## Sources

- E. Abbe, E. Boix-Adserà, and T. Misiakiewicz, *The merged-staircase property: a necessary and nearly sufficient condition for SGD learning of sparse functions on two-layer neural networks*, Proceedings of the 35th Conference on Learning Theory (COLT 2022), PMLR 178, 4782–4887, Definition 1. <https://proceedings.mlr.press/v178/abbe22a.html>
