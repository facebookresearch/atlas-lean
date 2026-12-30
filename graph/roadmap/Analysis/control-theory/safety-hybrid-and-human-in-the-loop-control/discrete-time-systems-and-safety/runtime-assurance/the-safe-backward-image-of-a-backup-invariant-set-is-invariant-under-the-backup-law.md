# The safe backward image of a backup-invariant set is invariant under the backup law

Let $X$ and $U$ be the state and input sets of the discrete-time system $x(k+1) = F(x(k), u(k))$, where $F : X \times U \to X$. For a backup law $u_b : X \to U$, write $\phi(i; x)$ for the state after $i$ backup steps from $x$, with $\phi(0; x) = x$. Let $C_A \subseteq X$ be a constraint set and $C_b \subseteq C_A$ a set invariant under the backup law: $\phi(1; x) \in C_b$ for every $x \in C_b$. For any natural number horizon $N \ge 0$ let

$$C_S = \{x \in X : \phi(i; x) \in C_A \text{ for } i = 0, \dots, N - 1, \text{ and } \phi(N; x) \in C_b\}.$$

Then:

1. $C_b \subseteq C_S \subseteq C_A$;
2. $C_S$ is invariant under the backup law: $\phi(1; x) \in C_S$ for every $x \in C_S$;
3. for any sequence of desired inputs $u_{\mathrm{des}} : \mathbb N \to U$, the simulation-based simplex filter keeps every trajectory starting in $C_S$ inside $C_S$, and hence inside $C_A$. At time $k$ it applies $u_{\mathrm{des}}(k)$ if $F(x(k), u_{\mathrm{des}}(k)) \in C_S$ and $u_b(x(k))$ otherwise.

Hobbs et al. assume $N \ge 1$; the general case for all $N \ge 0$ (with $C_S = C_b$ at $N = 0$) is proved here.

## Proof sketch

For part 1, a point of $C_b$ stays in $C_b \subseteq C_A$ under the backup law, and $i = 0$ gives $C_S \subseteq C_A$. For part 2, let $x \in C_S$ and $y = \phi(1; x)$, so that $\phi(i; y) = \phi(i + 1; x)$. For $i + 1 < N$ this lies in $C_A$; for $i = N - 1$ it equals $\phi(N; x) \in C_b \subseteq C_A$; and $\phi(N; y) = \phi(1; \phi(N; x)) \in C_b$ by the invariance of $C_b$. For part 3, induct on time. An accepted desired input passes the membership test for the next state; otherwise part 2 keeps the next state in $C_S$ under the backup input.

## Remarks

The source's claims beyond the statement above. Hobbs et al. use a simulated backup trajectory to test membership in $C_S$. This lets the filter operate in a region that can extend beyond $C_b$ without an explicit description of that region (arXiv:2110.03506v2, equation (26), p. 34, and Algorithm 2, p. 35).

## Sources

- K. L. Hobbs, M. L. Mote, M. C. L. Abate, S. D. Coogan and E. M. Feron, "Runtime assurance for safety-critical systems: an introduction to safety filtering approaches for complex control systems", *IEEE Control Systems Magazine* 43(2), 2023, <https://arxiv.org/abs/2110.03506>, the implicit simplex filter: Algorithm 2 (simulation-based simplex filter) and the safe backward image (26) of a backup set $C_b \subseteq C_A$ invariant under the backup law, stated to be forward invariant under the backup law so that the filter renders the closed loop forward invariant in it (pp. 34–35). The invariance proof is written out on the page.
