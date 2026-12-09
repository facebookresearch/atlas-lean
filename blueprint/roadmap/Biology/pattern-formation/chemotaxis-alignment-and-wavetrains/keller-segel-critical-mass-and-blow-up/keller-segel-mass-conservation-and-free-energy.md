# Mass conservation and free-energy dissipation in Keller–Segel

Smooth strictly positive rapidly decaying solutions of the two-dimensional parabolic–elliptic Patlak–Keller–Segel system conserve total mass $M = \int u\, dx$ and monotonically decrease the Lyapunov free-energy functional $\mathcal{F}[u] = \int u \ln u\, dx - \frac{\chi}{2} \int u v\, dx$ at rate $-\int u |\nabla(\ln u - \chi v)|^2\, dx \le 0$.

**Setting.** Let $(u, v)$ be a smooth, strictly positive, rapidly decaying solution of the whole-plane 2D parabolic–elliptic PKS system on $\mathbb{R}^2 \times [0, T)$ with $\chi > 0$ and initial mass $M = \int_{\mathbb{R}^2} u_0(x)\, dx > 0$. Define the **Keller–Segel free energy**

$$\mathcal{F}[u(t)] = \int_{\mathbb{R}^2} u(x, t) \ln u(x, t)\, dx + \frac{\chi}{4\pi} \iint_{\mathbb{R}^2 \times \mathbb{R}^2} u(x, t)\, \ln|x - y|\, u(y, t)\, dx\, dy.$$

**Theorem (Mass conservation and free-energy dissipation).** For every $t \in (0, T)$:

1. **Mass conservation:** $\frac{d}{dt} \int_{\mathbb{R}^2} u(x, t)\, dx = 0$, so $\int_{\mathbb{R}^2} u(x, t)\, dx = M$.
2. **Free-energy dissipation identity:** Rewriting the equation in Wasserstein gradient-flow form $\partial_t u = \nabla \cdot \bigl(u \nabla(\ln u - \chi v)\bigr)$, integration by parts yields

$$\frac{d}{dt} \mathcal{F}[u(t)] = -\int_{\mathbb{R}^2} u(x, t)\, \bigl|\nabla\bigl(\ln u(x, t) - \chi v(x, t)\bigr)\bigr|^2\, dx \le 0.$$

Hence $\mathcal{F}[u(t)] \le \mathcal{F}[u_0]$ for all $t \in [0, T)$.

## Expansion

Statement prerequisites:

- [Two-dimensional parabolic–elliptic Patlak–Keller–Segel system](two-dimensional-parabolic-elliptic-keller-segel-system.md)

Proof prerequisites:

- [Two-dimensional parabolic–elliptic Patlak–Keller–Segel system](two-dimensional-parabolic-elliptic-keller-segel-system.md)

## Sources

- J. Dolbeault and B. Perthame, "Optimal critical mass in the two dimensional Keller–Segel model in $\mathbb{R}^2$", *Comptes Rendus Mathématique* 339(9) (2004), 611–616 (free-energy functional and dissipation). <https://doi.org/10.1016/j.crma.2004.08.011>
- A. Blanchet, J. Dolbeault, and B. Perthame, "Two-dimensional Keller–Segel model: Optimal critical mass and qualitative properties of the solutions", *Electronic Journal of Differential Equations* 2006(44) (2006), 1–33, Sec. 2 (free-energy dissipation identity). <https://ejde.math.txstate.edu/Volumes/2006/44/blanchet.pdf>
