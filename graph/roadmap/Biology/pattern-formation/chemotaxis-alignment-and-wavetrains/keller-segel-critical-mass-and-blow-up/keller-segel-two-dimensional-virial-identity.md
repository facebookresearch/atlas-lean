# Two-dimensional Keller–Segel virial identity

For any sufficiently regular nonnegative solution of the whole-plane two-dimensional parabolic–elliptic Patlak–Keller–Segel system with finite second moment $I(t) = \int_{\mathbb{R}^2} |x|^2 u(x, t)\, dx$, the time derivative of $I(t)$ equals the exact constant $4 M (1 - \chi M / (8\pi))$, isolating the critical mass $M_c = 8\pi / \chi$.

**Setting.** Let $(u, v)$ be a smooth, nonnegative, rapidly decaying solution of the whole-plane 2D parabolic–elliptic PKS system ($\chi > 0$, mass $M = \int_{\mathbb{R}^2} u_0\, dx > 0$) on $\mathbb{R}^2 \times [0, T)$ with finite second moment $I(t) = \int_{\mathbb{R}^2} |x|^2 u(x, t)\, dx < \infty$. Mass is conserved on $(0, T)$, and the time derivative of the second-moment integrand $|x|^2 \partial_t u$ has, near each time $t \in (0, T)$, an integrable bound that is locally uniform in time (the source-backed analytic conditions that make differentiation under the integral sign and whole-plane integration by parts legitimate).

**Theorem (Exact 2D virial / second-moment identity).** For every $t \in (0, T)$,

$$\frac{d}{dt} \int_{\mathbb{R}^2} |x|^2\, u(x, t)\, dx = 4 M \left(1 - \frac{\chi M}{8\pi}\right).$$

Consequently, $I(t)$ evolves linearly in time:

$$I(t) = I(0) + 4 M \left(1 - \frac{\chi M}{8\pi}\right) t \qquad (t \in [0, T)).$$

## Sources

- J. Dolbeault and B. Perthame, "Optimal critical mass in the two dimensional Keller–Segel model in $\mathbb{R}^2$", *Comptes Rendus Mathématique* 339(9) (2004), 611–616 (whole-plane 2D virial identity and $8\pi$ critical mass). <https://doi.org/10.1016/j.crma.2004.08.011>
- A. Blanchet, J. Dolbeault, and B. Perthame, "Two-dimensional Keller–Segel model: Optimal critical mass and qualitative properties of the solutions", *Electronic Journal of Differential Equations* 2006(44) (2006), 1–33, §2.1 (second-moment virial identity). <https://ejde.math.txstate.edu/Volumes/2006/44/blanchet.pdf>
- W. Jäger and S. Luckhaus, "On explosions of solutions to a system of partial differential equations modelling chemotaxis", *Transactions of the American Mathematical Society* 329(2) (1992), 819–824 (historical radial bounded-domain precursor). <https://doi.org/10.1090/S0002-9947-1992-1046835-6>
