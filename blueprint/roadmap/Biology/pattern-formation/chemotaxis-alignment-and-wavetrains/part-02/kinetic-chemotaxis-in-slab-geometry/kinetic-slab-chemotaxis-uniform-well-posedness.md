# Kinetic slab chemotaxis: uniform well-posedness

This page concerns a kinetic model of chemotaxis for cells that move between two parallel membranes (slab geometry), with a small parameter, the inverse tumbling rate. It asks whether the model has a solution on a time interval that does not shrink with the parameter, and which bounds on that solution hold uniformly in the parameter.

**Kinetic model.** Let $X = (0, \ell)$ be the gap between two parallel membranes, $V = (-1, 1)$ the set of velocities and $Q = X \times V$ the phase space, with inflow boundary $\Gamma^{in} = \{0\} \times (0,1) \cup \{\ell\} \times (-1, 0)$ and outflow boundary $\Gamma^{out} = \{0\} \times (-1,0) \cup \{\ell\} \times (0,1)$. For a parameter $\varepsilon > 0$ (inverse tumbling rate), a cell density $u^\varepsilon(x, v, t)$ and a chemoattractant $c^\varepsilon(x, t)$ solve

$$
\begin{aligned}
\varepsilon^2 \partial_t u^\varepsilon + \varepsilon v\, \partial_x u^\varepsilon + \sigma(x)\,(u^\varepsilon - \bar u^\varepsilon) &= \varepsilon \alpha\, v\, \partial_x c^\varepsilon\, \bar u^\varepsilon && \text{in } Q \times (0, T),\\
\partial_t c^\varepsilon - D\,\partial_{xx} c^\varepsilon + \beta c^\varepsilon &= \gamma \bar u^\varepsilon && \text{in } X \times (0, T),
\end{aligned}
$$

where $\bar u^\varepsilon = \tfrac12 \int_V u^\varepsilon\,\mathrm{d}v$ is the velocity average, with velocity-independent data $u^\varepsilon = \bar g_u$ on $\Gamma^{in}$, $c^\varepsilon = \bar g_c$ on $\partial X$, $u^\varepsilon(0) = \bar u_0$, $c^\varepsilon(0) = \bar c_0$.

**Notation.** On $\Gamma = \Gamma^{in} \cup \Gamma^{out}$, $|v|\,\mathrm{d}\Gamma$ is the boundary measure weighted by $|v|$. $L^2(\Gamma^{out}; |v|\,\mathrm{d}\Gamma)$ is the space of functions on $\Gamma^{out}$ whose square is integrable for this measure. For a Banach space $Y$, $C^k([0,T]; Y)$, $L^2(0,T; Y)$ and $H^k(0,T; Y)$ are the usual spaces of $Y$-valued functions of time. $C^0(L^2(Q))$ and $L^2(L^2(\cdot))$ are short for $C^0([0,T]; L^2(Q))$ and $L^2(0,T; L^2(\cdot))$.

**Hypotheses.** $\alpha, \beta, \gamma \ge 0$, $D > 0$, and $\varepsilon^*, T^* > 0$ are fixed constants. The tumbling rate $\sigma \in L^\infty(X)$ satisfies $0 < \sigma_{\min} \le \sigma(x) \le \sigma_{\max}$. The initial data satisfy $\bar u_0 \in H^2(X)$ and $\bar c_0 \in H^4(X)$. The boundary data $\bar g_u, \bar g_c \in W^{2,\infty}(0, T^*; \mathbb{R}^2)$ give the values at the two end points $x = 0$ and $x = \ell$. The same symbols denote their extensions to $X$ that are linear in $x$. The data are compatible: $\bar g_u(0) = \bar u_0$, $\bar g_c(0) = \bar c_0$ and $\partial_t \bar g_c(0) = D\,\partial_{xx} \bar c_0 - \beta \bar c_0 + \gamma \bar u_0$ on $\partial X$.

**Theorem.** There is $T > 0$ such that for all $0 < \varepsilon \le \varepsilon^*$ the kinetic system has a unique solution $u^\varepsilon \in C^1([0,T]; L^2(Q))$ with $v\,\partial_x u^\varepsilon \in C^0([0,T]; L^2(Q))$ and $c^\varepsilon \in H^2(0,T; L^2(X)) \cap H^1(0,T; H^2(X))$, and, uniformly in $\varepsilon$, $\|u^\varepsilon\|_{C^0(L^2(Q))} \le C$, $\|u^\varepsilon - \bar u^\varepsilon\|_{L^2(L^2(Q))} \le C\varepsilon$ and the outflow trace satisfies $\|u^\varepsilon - \bar g_u\|_{L^2(L^2(\Gamma^{out}; |v|\,\mathrm{d}\Gamma))} \le C\sqrt{\varepsilon}$.

## Expansion

The kinetic operator $\mathcal{A}^\varepsilon w = \varepsilon^{-1} v\,\partial_x w + \varepsilon^{-2} \sigma (w - \bar w)$ with homogeneous inflow data is maximal monotone on $L^2(Q)$, so the linearized problem is solved by a contraction semigroup; a fixed-point map $z \mapsto (\bar c, u)$, where $\bar c$ solves the parabolic equation with source $\gamma \bar z$ and $u$ solves the kinetic equation with drift $\partial_x \bar c$, is a contraction on a short time interval chosen independently of $\varepsilon$. The energy identity, with the boundary term $\int_{\Gamma^{out}} - \int_{\Gamma^{in}}$ weighted by $|v|$, gives the $\varepsilon$-uniform bounds; the relaxation term controls $u^\varepsilon - \bar u^\varepsilon$ at order $\varepsilon$. A difficulty specific to the slab is that velocities near $0$ are tangent to the membranes, so outflow traces are controlled only in the weighted measure $|v|\,\mathrm{d}\Gamma$.

## Sources

- Herbert Egger, Kathrin Hellmuth, Nora Philippi and Matthias Schlottbom, "A kinetic chemotaxis model and its diffusion limit in slab geometry", arXiv (2024), arXiv:2408.17243, Theorem 2 (bounds (a)-(c)), <https://doi.org/10.48550/arXiv.2408.17243>.
