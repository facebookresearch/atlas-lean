# Diffusion limit of slab chemotaxis with O(ε) rate

This page concerns the kinetic chemotaxis model for cells between two parallel membranes as the inverse tumbling rate tends to 0. It asks which macroscopic drift-diffusion system describes the limit, and how fast the kinetic solutions approach it when the tumbling rate is smooth.

**Kinetic model.** Let $X = (0, \ell)$ be the gap between two parallel membranes, $V = (-1, 1)$ the set of velocities and $Q = X \times V$ the phase space, with inflow boundary $\Gamma^{in} = \{0\} \times (0,1) \cup \{\ell\} \times (-1, 0)$. For a parameter $\varepsilon > 0$ (inverse tumbling rate), a cell density $u^\varepsilon(x, v, t)$ and a chemoattractant $c^\varepsilon(x, t)$ solve

$$
\begin{aligned}
\varepsilon^2 \partial_t u^\varepsilon + \varepsilon v\, \partial_x u^\varepsilon + \sigma(x)\,(u^\varepsilon - \bar u^\varepsilon) &= \varepsilon \alpha\, v\, \partial_x c^\varepsilon\, \bar u^\varepsilon && \text{in } Q \times (0, T),\\
\partial_t c^\varepsilon - D\,\partial_{xx} c^\varepsilon + \beta c^\varepsilon &= \gamma \bar u^\varepsilon && \text{in } X \times (0, T),
\end{aligned}
$$

where $\bar u^\varepsilon = \tfrac12 \int_V u^\varepsilon\,\mathrm{d}v$ is the velocity average, with velocity-independent data $u^\varepsilon = \bar g_u$ on $\Gamma^{in}$, $c^\varepsilon = \bar g_c$ on $\partial X$, $u^\varepsilon(0) = \bar u_0$, $c^\varepsilon(0) = \bar c_0$.

**Hypotheses.** $\alpha, \beta, \gamma \ge 0$, $D > 0$, and $\varepsilon^*, T^* > 0$ are fixed constants. The tumbling rate $\sigma \in L^\infty(X)$ satisfies $0 < \sigma_{\min} \le \sigma(x) \le \sigma_{\max}$. The initial data satisfy $\bar u_0 \in H^2(X)$ and $\bar c_0 \in H^4(X)$. The boundary data $\bar g_u, \bar g_c \in W^{2,\infty}(0, T^*; \mathbb{R}^2)$ give the values at $x = 0$ and $x = \ell$, and the same symbols denote their extensions to $X$ that are linear in $x$. The data are compatible: $\bar g_u(0) = \bar u_0$, $\bar g_c(0) = \bar c_0$ and $\partial_t \bar g_c(0) = D\,\partial_{xx} \bar c_0 - \beta \bar c_0 + \gamma \bar u_0$ on $\partial X$.

**Kinetic solutions.** For $0 < \varepsilon \le \varepsilon^*$, $(u^\varepsilon, c^\varepsilon)$ are the solutions on $[0,T]$ given by [Kinetic slab chemotaxis: uniform well-posedness](kinetic-slab-chemotaxis-uniform-well-posedness.md).

**Notation.** A function of $x$ alone is also viewed as a function on $Q$ that is constant in $v$. For a Banach space $Y$, $L^p(0,T; Y)$ and $H^k(0,T; Y)$ are the usual spaces of $Y$-valued functions of time. $L^\infty(L^2(Q))$ and $L^\infty(H^1(X))$ are short for $L^\infty(0,T; L^2(Q))$ and $L^\infty(0,T; H^1(X))$. $\langle a, b \rangle$ is the $L^2(X)$ inner product. The data-lifted variables are $u^\varepsilon - \bar g_u$, $\bar u^0 - \bar g_u$, $c^\varepsilon - \bar g_c$ and $c^0 - \bar g_c$.

**Weak solution.** A weak solution of the Keller-Segel system below is a pair $(\bar u^0, c^0)$ with $\bar u^0 \in L^2(0,T; H^1(X)) \cap H^1(0,T; H^{-1}(X))$ and $c^0 \in L^2(0,T; H^2(X)) \cap H^1(0,T; L^2(X))$. The equation for $c^0$ holds a.e. The conditions $\bar u^0 = \bar g_u$ and $c^0 = \bar g_c$ on $\partial X$, $\bar u^0(0) = \bar u_0$ and $c^0(0) = \bar c_0$ hold in the trace sense. The equation for $\bar u^0$ holds in the weak sense $\langle \partial_t \bar u^0, \bar\phi \rangle + \langle \bar\mu\, \partial_x \bar u^0 - \bar\chi\, \partial_x c^0\, \bar u^0, \partial_x \bar\phi \rangle = 0$ for all $\bar\phi \in H^1_0(X)$ and a.a. $t \in (0,T)$.

**Theorem.** As $\varepsilon \to 0$, $u^\varepsilon \rightharpoonup \bar u^0$ weakly in $L^2(0,T; L^2(Q))$ and $c^\varepsilon \to c^0$ in $L^2(0,T; H^1(X))$, where $(\bar u^0, c^0)$ is the unique weak solution of

$$
\partial_t \bar u^0 - \partial_x\big(\bar\mu\, \partial_x \bar u^0 - \bar\chi\, \partial_x c^0\, \bar u^0\big) = 0, \qquad \partial_t c^0 - D\,\partial_{xx} c^0 + \beta c^0 = \gamma \bar u^0,
$$

with Dirichlet data $\bar g_u, \bar g_c$ and coefficients

$$
\bar\mu(x) = \frac{1}{\sigma(x)} \cdot \frac12 \int_{-1}^{1} v^2\,\mathrm{d}v = \frac{1}{3\sigma(x)}, \qquad \bar\chi(x) = \alpha\, \bar\mu(x).
$$

If moreover $\sigma \in W^{1,\infty}(X)$, then (with the data-lifted variables) $\|u^\varepsilon - \bar u^0\|_{L^\infty(L^2(Q))} + \|c^\varepsilon - c^0\|_{L^\infty(H^1(X))} \le C\varepsilon$ with $C$ independent of $\varepsilon$.

## Expansion

Integrating the kinetic equation against $1$ and $v$ gives the moment system: the flux $j^\varepsilon = \tfrac{1}{2\varepsilon}\int_V v u^\varepsilon\,\mathrm{d}v$ satisfies $j^\varepsilon = -\bar\mu\, \partial_x \bar u^\varepsilon + \bar\chi\, \partial_x c^\varepsilon \bar u^\varepsilon + O(\varepsilon)$, which produces the Keller-Segel limit. The rate follows by comparing $u^\varepsilon$ with the Chapman-Enskog ansatz $\bar u^0 - \varepsilon \sigma^{-1} v(\partial_x \bar u^0 - \alpha \partial_x c^0 \bar u^0)$ and absorbing the boundary-layer terms.

## Sources

- Herbert Egger, Kathrin Hellmuth, Nora Philippi and Matthias Schlottbom, "A kinetic chemotaxis model and its diffusion limit in slab geometry", arXiv (2024), arXiv:2408.17243, Theorem 3 (including the rate estimate (eq:asym)), <https://doi.org/10.48550/arXiv.2408.17243>.
