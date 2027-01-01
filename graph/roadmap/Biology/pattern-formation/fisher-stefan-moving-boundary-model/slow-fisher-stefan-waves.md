# Slow Fisher–Stefan waves

**Setting.** Consider [Fisher–Stefan travelling waves](fisher-stefan-travelling-waves.md) $U(z)$ on $z < 0$ with $U'' + cU' + U(1-U) = 0$, $U(-\infty) = 1$, $U(0) = 0$ and $c = -\kappa U'(0)$.

Write $V_0$ for the phase-plane trajectory of the [exact stationary Fisher–Stefan wave](stationary-and-slow-fisher-stefan-waves.md), the case $c = 0$. The statement below is the formal expansion of the source: it assumes, as the source does, that the waves exist for small $|c|$ and that their trajectories $V$ have such an expansion in $c$.

**Proposition (slow waves).** For $|c| \ll 1$, the expansion $V(U) = V_0(U) + cV_1(U) + c^2V_2(U) + O(c^3)$ with $V_k(1) = 0$ gives $V(0) = -1/\sqrt3 + O(c)$, hence

$$\kappa(c) = \sqrt3\,c + O(c^2),\qquad c \sim \frac{\kappa}{\sqrt3}\quad(\kappa \to 0),$$

for both slowly invading ($\kappa > 0$) and slowly receding ($\kappa < 0$) waves; the paper carries the expansion to $O(c^3)$, which is accurate for $|c| \lesssim 0.5$.

## Depends on

- [Invading and receding Fisher–Stefan travelling waves](fisher-stefan-travelling-waves.md)
- [The exact stationary Fisher–Stefan wave](stationary-and-slow-fisher-stefan-waves.md), for $V_0$

## Proof depends on

- [Invading and receding Fisher–Stefan travelling waves](fisher-stefan-travelling-waves.md)
- [The exact stationary Fisher–Stefan wave](stationary-and-slow-fisher-stefan-waves.md), for $V_0(0) = -1/\sqrt3$

## Expansion

In the slow-wave expansion the $O(1)$ problem is the stationary one, and $\kappa = -c/V(0) = -c/(V_0(0) + O(c)) = \sqrt3\,c + O(c^2)$.

## Sources

- M. El-Hachem, S. W. McCue and M. J. Simpson, "Invading and receding sharp-fronted travelling waves", Bulletin of Mathematical Biology (2021), <https://doi.org/10.1007/s11538-021-00862-y>. Numbering as in the preprint arXiv:2008.00662v3 (<https://arxiv.org/abs/2008.00662>): Section 3.3.2, Equations (26)–(28).
