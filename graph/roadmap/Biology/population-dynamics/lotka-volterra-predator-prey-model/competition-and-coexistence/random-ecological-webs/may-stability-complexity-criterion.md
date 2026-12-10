# May's stability–complexity criterion via the circular law

In May's unstructured random community matrix $M_S = -d I_S + A_S$ with connectance $C$ and interaction variance $\sigma^2$, the rescaled spectrum converges to the uniform circular law on the disk of radius $\sigma\sqrt{S C}$, producing a sharp phase transition in local stability at $\sigma\sqrt{S C} = d$.

**Setting.** Let $M_S = -d I_S + A_S$ be May's unstructured ($\rho = 0$) random community matrix ensemble with fixed $d > 0$, fixed connectance $C \in (0, 1]$, and off-diagonal entries $A_{ij} = \sigma\sqrt{C}\, \xi_{ij}$ where $\xi_{ij}$ are i.i.d. draws from a fixed zero-mean unit-variance atom distribution with finite fourth moment (and sub-Gaussian tails for edge regularity), scaled with $S$ so that the complexity radius $r = \sigma \sqrt{S C} > 0$ stays fixed as $S \to \infty$.

**Theorem (May's stability–complexity threshold).**

1. **Circular-law bulk limit:** The empirical spectral distribution of $r^{-1} A_S$ converges weakly in probability (and almost surely under finite fourth moment) to the uniform probability measure on the closed unit disk $\{z \in \mathbb{C} : |z| \le 1\}$.
2. **Rightmost eigenvalue and sharp stability transition:** Under the edge regularity condition, the spectral abscissa $\alpha(M_S) = \max_k \operatorname{Re}(\lambda_k(M_S))$ satisfies $\alpha(M_S) \to -d + r$ in probability as $S \to \infty$. Consequently,

$$\lim_{S \to \infty} \mathbb{P}(M_S \text{ is Hurwitz}) = \begin{cases} 1 & \text{if } \sigma\sqrt{S C} < d, \\ 0 & \text{if } \sigma\sqrt{S C} > d. \end{cases}$$

Thus increasing species richness $S$, connectance $C$, or interaction variance $\sigma^2$ until $\sigma^2 S C$ exceeds $d^2$ destabilizes an unstructured random ecological web.

## Depends on

- [May's random ecological community matrix ensemble](may-random-community-matrix-model.md)

## Proof depends on

- [May's random ecological community matrix ensemble](may-random-community-matrix-model.md)

## Expansion

Decompose into three self-contained random-matrix sub-results:

1. Tao–Vu circular law for i.i.d. zero-mean finite-variance non-Hermitian matrices, adapted to zero diagonal entries (which contribute a vanishing norm perturbation at scale $S^{-1/2}$).
2. No-outlier / spectral-radius convergence $\rho(r^{-1} A_S) \to 1$ in probability under finite fourth moment (Bai–Yin / Geman–Tao–Vu spectral radius bound).
3. Deduction of the sharp $0$–$1$ Hurwitz probability transition at $\sigma\sqrt{SC} = d$ from the spectral shift $\lambda_k(M_S) = -d + \lambda_k(A_S)$.

## Sources

- R. M. May, "Will a Large Complex System be Stable?", *Nature* 238 (1972), 413–414. <https://doi.org/10.1038/238413a0>
- T. Tao, V. Vu, and M. Krishnapur, "Random matrices: Universality of ESDs and the circular law", *The Annals of Probability* 38(5) (2010), 2023–2065, <https://doi.org/10.1214/10-AOP534>; Theorem 1.13 (circular law) in the preprint arXiv:0807.4898v5.
- S. Allesina and S. Tang, "Stability criteria for complex ecosystems", *Nature* 483 (2012), 205–208. <https://doi.org/10.1038/nature10832>
