# Supercritical finite-time blow-up above the 8pi mass threshold

Whenever a nonnegative finite-second-moment initial density for the whole-plane two-dimensional parabolic–elliptic Keller–Segel system has supercritical mass $M > 8\pi / \chi$, no smooth global solution can exist, and the maximal existence time obeys $T^* \le I(0) / \bigl(4 M (\chi M / (8\pi) - 1)\bigr)$.

**Setting.** Let $u_0 \in L^1_+(\mathbb{R}^2)$ be a nonnegative initial density with finite second moment $I(0) = \int_{\mathbb{R}^2} |x|^2 u_0(x)\, dx < \infty$ and total mass $M = \int_{\mathbb{R}^2} u_0(x)\, dx$.

**Theorem (Supercritical finite-time blow-up).** Suppose $M > 8\pi / \chi$ ($\chi > 0$). Then no smooth, nonnegative, rapidly decaying solution of the whole-plane 2D parabolic–elliptic PKS system exists for all $t \in [0, \infty)$. Specifically, the maximal existence time $T^*$ satisfies the explicit finite upper bound

$$T^* \le \frac{I(0)}{4 M \left(\dfrac{\chi M}{8\pi} - 1\right)} < \infty.$$

The proof is immediate from the virial identity: because $I(t) \ge 0$ for any nonnegative density $u(\cdot, t) \ge 0$ while $I(t) = I(0) - 4 M (\chi M / (8\pi) - 1) t$ decreases at a strictly positive constant rate, $I(t)$ would turn negative after the stated bound.

## Depends on

- [Two-dimensional Keller–Segel virial identity](keller-segel-two-dimensional-virial-identity.md)

## Proof depends on

- [Two-dimensional Keller–Segel virial identity](keller-segel-two-dimensional-virial-identity.md)

## Sources

- J. Dolbeault and B. Perthame, "Optimal critical mass in the two dimensional Keller–Segel model in $\mathbb{R}^2$", *Comptes Rendus Mathématique* 339(9) (2004), 611–616 (finite-time blow-up above $8\pi$). <https://doi.org/10.1016/j.crma.2004.08.011>
- A. Blanchet, J. Dolbeault, and B. Perthame, "Two-dimensional Keller–Segel model: Optimal critical mass and qualitative properties of the solutions", *Electronic Journal of Differential Equations* 2006(44) (2006), 1–33, §2.1 (Blow-up for super-critical masses). <https://ejde.math.txstate.edu/Volumes/2006/44/blanchet.pdf>
- W. Jäger and S. Luckhaus, "On explosions of solutions to a system of partial differential equations modelling chemotaxis", *Transactions of the American Mathematical Society* 329(2) (1992), 819–824 (historical radial bounded-domain blow-up). <https://doi.org/10.1090/S0002-9947-1992-1046835-6>
