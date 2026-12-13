# Leap complexity of a multi-index target function

The leap complexity $\operatorname{Leap}(h^*)$ of a Boolean or Gaussian multi-index function is the minimum, over all orderings of its nonzero spectral multi-indices, of the maximum $\ell_1$-degree jump on newly introduced coordinates.

Let $P \ge 1$, and let $h^* : \mathbb{R}^P \to \mathbb{R}$ be a nonconstant multi-index function with nonzero nonconstant basis elements $\mathcal{S}(h^*) = \{S_1, \dots, S_m\}$ ($m \ge 1$), where each $S_j = (S_j(1), \dots, S_j(P))$ lies in $\{0, 1\}^P$ in the Boolean Fourier case or in $\mathbb{Z}_+^P$ in the Gaussian Hermite case. Set $S_{\pi(0)} = 0^P$, and for any permutation $\pi \in \Pi_m$ and index $i \in \{1, \dots, m\}$ define the **newly introduced degree**

$$
\left\|S_{\pi(i)} \setminus \bigcup_{j=0}^{i-1} S_{\pi(j)}\right\|_1 = \sum_{k=1}^P S_{\pi(i)}(k) \, \mathbf{1}\{\,S_{\pi(j)}(k) = 0 \text{ for all } 0 \le j \le i - 1\,\}.
$$

The **leap complexity** of $h^*$ (Abbe–Boix-Adserà–Misiakiewicz Definition 1) is

$$
\operatorname{Leap}(h^*) = \min_{\pi \in \Pi_m} \max_{1 \le i \le m} \left\|S_{\pi(i)} \setminus \bigcup_{j=0}^{i-1} S_{\pi(j)}\right\|_1.
$$

In the Boolean setting, $\operatorname{Leap}(h^*) = 1$ if and only if $h^*$ satisfies the merged-staircase property, and in the Gaussian case each new coordinate is counted with multiplicity (Section 1.1). The source relates the leap complexity to the information exponent of Ben Arous, Gheissari, and Jagannath (Section 1.3).

## Depends on

- [Merged-staircase property for sparse multi-index functions](merged-staircase-property.md)
- [Hermite expansion and information exponent of a link function](hermite-expansion-and-information-exponent.md)

## Proof depends on

- [Merged-staircase property for sparse multi-index functions](merged-staircase-property.md)

## Sources

- E. Abbe, E. Boix-Adserà, and T. Misiakiewicz, *SGD learning on neural networks: leap complexity and saddle-to-saddle dynamics*, Proceedings of the 36th Conference on Learning Theory (COLT 2023), PMLR 195, 2552–2623, Definition 1. <https://proceedings.mlr.press/v195/abbe23a.html>
