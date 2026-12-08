# Hamilton–DeTurck short-time existence and uniqueness of Ricci flow

For any smooth Riemannian metric $g_0$ on a closed smooth manifold $M$, there exists $T > 0$ such that Hamilton's Ricci flow $\partial_t g = -2\operatorname{Ric}(g)$ with initial condition $g(0) = g_0$ has a unique smooth solution on $[0, T)$.

Let $M$ be a compact smooth $n$-dimensional manifold without boundary and let $g_0$ be a smooth Riemannian metric on $M$. Then:

1. (**Short-time existence.**) There exist $T > 0$ and a smooth one-parameter family of Riemannian metrics $g(t)$ on $M$ for $t \in [0, T)$ solving $\partial_t g = -2\operatorname{Ric}(g)$ with $g(0) = g_0$.
2. (**Uniqueness.**) If $g_1(t)$ on $[0, T_1)$ and $g_2(t)$ on $[0, T_2)$ are two smooth solutions of Ricci flow on $M$ with $g_1(0) = g_2(0) = g_0$, then $g_1(t) = g_2(t)$ for all $t \in [0, \min(T_1, T_2))$.

Because diffeomorphism invariance makes the Ricci operator only weakly parabolic, DeTurck's trick couples the flow to a background metric $\bar g$ via the strictly parabolic Ricci–DeTurck flow

$$\partial_t \tilde g = -2\operatorname{Ric}(\tilde g) + \mathcal{L}_W \tilde g, \qquad W^k = \tilde g^{ij}\left(\Gamma_{ij}^k(\tilde g) - \Gamma_{ij}^k(\bar g)\right),$$

and pulls back as $g(t) = \varphi_t^* \tilde g(t)$ along the one-parameter family of diffeomorphisms solving $\partial_t \varphi_t = -W(\varphi_t, t)$ with $\varphi_0 = \operatorname{Id}_M$.

## Depends on

- [Hamilton's Ricci flow equation](ricci-flow-equation.md)

## Proof depends on

- [Hamilton's Ricci flow equation](ricci-flow-equation.md)
- [Fundamental theorem of Riemannian geometry (Levi-Civita)](../../levi-civita-connection/levi-civita-exists-unique.md)

## Sources

- D. M. DeTurck, [*Deforming metrics in the direction of their Ricci tensors*](https://doi.org/10.4310/jdg/1214509286), J. Differential Geom. 18 (1983), 157–162.
- B. Chow and D. Knopf, [*The Ricci Flow: An Introduction*](https://doi.org/10.1090/surv/110), AMS, 2004, Ch. 3, §§3.2–3.4, Theorem 3.13.
