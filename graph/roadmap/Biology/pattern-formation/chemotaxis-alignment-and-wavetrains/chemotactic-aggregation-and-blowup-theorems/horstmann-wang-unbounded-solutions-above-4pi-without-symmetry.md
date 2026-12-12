# Horstmann-Wang theorem on unbounded solutions of the planar Keller-Segel system above mass 4 pi without symmetry

On any bounded smooth planar domain and for every mass above $4\pi/\chi$ that is not a multiple of $4\pi/\chi$, the fully parabolic Keller–Segel system has solutions that become unbounded, without any symmetry assumption.

Let $\Omega \subset \mathbb{R}^2$ be a bounded domain with smooth boundary, $\chi, \tau > 0$, and consider the Neumann problem $u_t = \Delta u - \chi\nabla\cdot(u\nabla v)$, $\tau v_t = \Delta v - v + u$ with smooth initial data $u_0 \ge 0$, $v_0 \ge 0$ and mass $m = \int_\Omega u_0\,dx$. Let $\mathcal{F}$ be the Lyapunov functional of the system.

**Theorem (Horstmann–Wang 2001).** Under the hypotheses above, for every $m$ with

$$
\chi m > 4\pi, \qquad \chi m \notin \{4\pi k : k \in \mathbb{N}\},
$$

there are smooth initial data of mass $m$ whose solution satisfies $\limsup_{t \to T_{\max}} \lVert u(t) \rVert_{L^\infty(\Omega)} = \infty$, with $T_{\max} \le \infty$. The proof shows that $\mathcal{F}$ is unbounded below on the set of data of mass $m$, while the energies of steady states of mass $m \notin 4\pi\mathbb{N}/\chi$ are bounded below, so a solution with very negative energy cannot converge to a steady state.

## Depends on

None.

## Proof depends on

- [Nagai-Senba-Yoshida and Gajewski-Zacharias theorem: global existence of Keller-Segel on bounded planar domains below mass 4 pi](nagai-senba-yoshida-trudinger-moser-global-existence-below-4pi.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Lyapunov functional and its unboundedness below for large mass
2. Compactness of steady states with mass not in the exceptional set and their energy bound
3. Contradiction argument showing unboundedness of the solution

## Sources

- [D. Horstmann and G. Wang, *Blow-up in a chemotaxis model without symmetry assumptions*, European J. Appl. Math. 12 (2001), 159-177](https://doi.org/10.1017/S0956792501004363)
