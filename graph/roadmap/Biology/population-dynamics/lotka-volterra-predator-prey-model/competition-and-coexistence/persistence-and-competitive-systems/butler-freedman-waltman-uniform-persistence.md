# Butler-Freedman-Waltman uniform persistence theorem for acyclic boundary flows

A dissipative semiflow on the closed positive cone is uniformly persistent when the boundary dynamics is covered by finitely many isolated invariant sets that form no cycle and whose stable sets lie in the boundary.

Let $X = \mathbb{R}^n_+$ with boundary $\partial X$ and interior $X^\circ$, and let $\pi$ be a continuous semiflow on $X$ leaving $\partial X$ and $X^\circ$ forward invariant. Assume $\pi$ is dissipative (there is a compact set attracting every point) and that the omega-limit sets of the restriction of $\pi$ to $\partial X$ are contained in $M = M_1 \cup \dots \cup M_k$, where the $M_i$ are pairwise disjoint, compact, isolated invariant sets of $\pi|_{\partial X}$ forming an acyclic covering: no chain $M_{i_1} \to M_{i_2} \to \dots \to M_{i_1}$ of boundary orbits connecting them exists.

**Theorem (Butler, Freedman and Waltman, 1986).** If moreover each $M_i$ is isolated for $\pi$ on all of $X$ and its stable set $W^s(M_i) = \{x : \omega(x) \ne \emptyset,\ \omega(x) \subseteq M_i\}$ satisfies $W^s(M_i) \subseteq \partial X$, then $\pi$ is uniformly persistent: there is $\varepsilon > 0$ such that for every $x \in X^\circ$

$$
\liminf_{t \to \infty} \operatorname{dist}\bigl(\pi(x, t), \partial X\bigr) \ge \varepsilon.
$$

The constant $\varepsilon$ is independent of $x$; the conclusion fails without acyclicity, as heteroclinic cycles on the boundary such as the May–Leonard cycle show.

## Depends on

None.

## Proof depends on

- [LaSalle's invariance principle](../../../../../Dynamics/smooth-dynamics/lasalle-s-invariance-principle/lasalle.md)
- [Lyapunov's direct method and Lyapunov's instability theorem](../../../../../Analysis/ordinary-differential-equations/lyapunov-s-direct-method/lyapunov-s-direct-method-and-lyapunov-s-instability-theorem.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Semiflows, dissipativity, isolated invariant sets, stable sets and acyclic coverings of the boundary flow.
2. The Butler–McGehee lemma: an omega-limit set that meets an isolated invariant set without being contained in it meets both its stable and unstable sets.
3. Weak persistence from the stable-set hypothesis and acyclicity, then uniform persistence by compactness of the global attractor.

## Sources

- [G. Butler, H. I. Freedman and P. Waltman, *Uniformly persistent systems*, Proc. Amer. Math. Soc. 96 (1986), 425-430](https://doi.org/10.1090/s0002-9939-1986-0822433-4)
- [G. Butler and P. Waltman, *Persistence in dynamical systems*, J. Differential Equations 63 (1986), 255-263](https://doi.org/10.1016/0022-0396%2886%2990049-5)
