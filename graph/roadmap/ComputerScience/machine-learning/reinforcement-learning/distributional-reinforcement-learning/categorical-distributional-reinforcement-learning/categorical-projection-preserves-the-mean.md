# The categorical projection preserves the mean on the grid interval

On laws supported in $[z_1, z_K]$, the categorical projection preserves the mean.

Fix a grid $z_1 < z_2 < \dots < z_K$ with $K \ge 2$. For every Borel probability measure $\nu$ on $\mathbb{R}$ supported in $[z_1, z_K]$, with $\Pi_{\mathcal{C}}$ the [categorical projection](../categorical-distributional-reinforcement-learning/categorical-projection.md),

$$\int t \, (\Pi_{\mathcal{C}} \nu)(dt) = \int w \, \nu(dw).$$

## Depends on

- [Categorical projection onto a fixed grid](../categorical-distributional-reinforcement-learning/categorical-projection.md)

## Proof depends on

- [Categorical projection onto a fixed grid](../categorical-distributional-reinforcement-learning/categorical-projection.md)

## Expansion

The mean of $\Pi_{\mathcal{C}} \nu$ is $\int \sum_i z_i h_i(w) \, \nu(dw)$, with the hat functions $h_i$ of Rowland and coauthors' Proposition 6. On $[z_i, z_{i+1}]$, $\sum_j z_j h_j(w) = z_i \frac{z_{i+1} - w}{z_{i+1} - z_i} + z_{i+1} \frac{w - z_i}{z_{i+1} - z_i} = w$, which gives the statement. **Clipped form (derived here, not in the source, and not part of the statement).** For $w < z_1$ the sum is $z_1$ and for $w > z_K$ it is $z_K$, so for every $\nu$ with a finite first moment $\int t \, (\Pi_{\mathcal{C}} \nu)(dt) = \int \min(\max(w, z_1), z_K) \, \nu(dw)$, the mean of $\nu$ clipped to $[z_1, z_K]$. Rowland and coauthors use the preservation property in the proof of their Theorem 2, where the expected values of categorical Q-learning follow ordinary Q-learning, and remark after the theorem that the projection preserves the expected value of the unprojected target.

## Sources

- M. Rowland, M. G. Bellemare, W. Dabney, R. Munos and Y. W. Teh, *An Analysis of Categorical Distributional Reinforcement Learning*, Proceedings of the 21st International Conference on Artificial Intelligence and Statistics (AISTATS 2018); numbers from arXiv:1802.08163v1, <https://arxiv.org/abs/1802.08163v1>: Section 4.3, the remark after Theorem 2; appendix Section 7, Proposition 6 (hat functions); appendix Section 9, proof of Theorem 2 (the expected returns follow ordinary Q-learning because the targets lie in $[z_1, z_K]$).
