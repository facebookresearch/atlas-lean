# Fenichel's first theorem: persistence of normally hyperbolic critical manifolds

**Setting.** Let $k, l \ge 1$ be integers and let $f \colon \mathbb{R}^k \times \mathbb{R}^l \times \mathbb{R} \to \mathbb{R}^k$ and $g \colon \mathbb{R}^k \times \mathbb{R}^l \times \mathbb{R} \to \mathbb{R}^l$ be smooth. For a parameter $\varepsilon > 0$ consider the slow–fast system

$$\dot u = f(u, v, \varepsilon), \qquad \dot v = \varepsilon\, g(u, v, \varepsilon),$$

with fast variable $u \in \mathbb{R}^k$ and slow variable $v \in \mathbb{R}^l$. In the slow time $\tau = \varepsilon t$ it reads $\varepsilon\, du/d\tau = f(u, v, \varepsilon)$, $dv/d\tau = g(u, v, \varepsilon)$. At $\varepsilon = 0$ every point of the zero set $\{f(u, v, 0) = 0\}$ is an equilibrium of the fast limit $\dot u = f(u, v, 0)$, $\dot v = 0$, and the reduced system is $0 = f(u, v, 0)$, $dv/d\tau = g(u, v, 0)$.

A **critical manifold** is a compact $l$-dimensional submanifold $M_0 \subset \mathbb{R}^{k+l}$, possibly with boundary, contained in $\{f(u, v, 0) = 0\}$. It is **normally hyperbolic** when, at every point $(u, v) \in M_0$, every eigenvalue $\lambda$ of the $k \times k$ Jacobian matrix $\partial f/\partial u\,(u, v, 0)$ has $\operatorname{Re} \lambda \ne 0$. A manifold $M$ is **locally invariant** under a flow when an orbit starting on $M$ can leave $M$ only through the boundary of $M$.

**Theorem (Fenichel's first theorem).** Let $M_0$ be a normally hyperbolic critical manifold. Then there is $\varepsilon_0 > 0$ such that for every $\varepsilon \in (0, \varepsilon_0)$ the system has a manifold $M_\varepsilon$ that is diffeomorphic to $M_0$, lies within distance $O(\varepsilon)$ of $M_0$ as $\varepsilon \to 0$, and is locally invariant under the flow of the system.

If moreover $M_0 = \{(p_0(v), v) : v \in C\}$ is the graph of a function $p_0$ over a compact set $C \subset \mathbb{R}^l$, then $M_\varepsilon = \{(p_\varepsilon(v), v) : v \in C\}$ is the graph of a perturbation $p_\varepsilon$ of $p_0$. The flow on $M_\varepsilon$ in the slow time is $dv/d\tau = g(p_\varepsilon(v), v, \varepsilon)$, and as $\varepsilon \to 0$ it tends to the reduced flow $dv/d\tau = g(p_0(v), v, 0)$ on $M_0$.

Here the smooth data $f,g,M_0$ are $C^\infty$. For each fixed integer $r \ge 1$, the perturbed manifolds and diffeomorphisms are taken in class $C^r$, with $\varepsilon_0$ allowed to depend on $r$. The distance bound means that the Hausdorff distance in the maximum norm is at most $K\varepsilon$ for some $K > 0$ independent of $\varepsilon$. In the graph case $p_\varepsilon \to p_0$ and the slow vector fields converge to the reduced vector field uniformly on $C$, as $\varepsilon \downarrow 0$.

## Remarks

The source's claims beyond the statement above.

- To obtain $C^r$ manifolds $M_\varepsilon$ for an integer $r \ge 1$, $f$ and $g$ should be $C^{r+1}$ functions of $(u, v, \varepsilon)$ and $M_0$ a $C^{r+1}$ submanifold (Hek, Section 1.1, p. 348, referring to Fenichel 1979).
- Fenichel's second theorem: if at every point of $M_0$ the Jacobian $\partial f/\partial u\,(u, v, 0)$ has $m$ eigenvalues with negative real part and $n$ with positive real part, $m + n = k$, then for small $\varepsilon > 0$ the $(l + m)$-dimensional stable manifold and the $(l + n)$-dimensional unstable manifold of $M_0$ persist as locally invariant manifolds $W^s(M_\varepsilon)$ and $W^u(M_\varepsilon)$, within distance $O(\varepsilon)$ of and diffeomorphic to those of $M_0$ (Hek, Theorem 4, p. 359). Solutions in $W^s(M_\varepsilon)$ approach $M_\varepsilon$ at an exponential rate in forward time, as long as they stay in a neighbourhood of $M_\varepsilon$ (Hek, pp. 359–360).
- A version for invariant manifolds without boundary: if $F$ is a $C^r$ vector field on $\mathbb{R}^n$, $r \ge 1$, and $M$ is a compact connected $C^r$ manifold that is normally hyperbolic and invariant under the flow of $F$, then every $C^r$ vector field sufficiently $C^1$-close to $F$ has an invariant $C^r$ manifold diffeomorphic to $M$ (Eilertsen and Schnell, Section 4.1, Theorem 1, p. 21, stated there as due to Fenichel).

## Sources

- G. Hek, "Geometric singular perturbation theory in biological practice", *Journal of Mathematical Biology* 60 (2010), 347–386, Section 1.1 (pp. 348–349) for the setting and definitions, Theorem 2 and the discussion after it (pp. 354–355, equation (2.1)) for the statement. <https://doi.org/10.1007/s00285-009-0266-7>
- N. Fenichel, "Geometric singular perturbation theory for ordinary differential equations", *Journal of Differential Equations* 31(1) (1979), 53–98, Theorem 9.1 (not read; unverified). <https://doi.org/10.1016/0022-0396(79)90152-9>
- J. Eilertsen and S. Schnell, "The quasi-steady-state approximations revisited: Timescales, small parameters, singularities, and normal forms in enzyme kinetics", *Mathematical Biosciences* 325 (2020), 108339 (not read; unverified), <https://doi.org/10.1016/j.mbs.2020.108339>; arXiv:1911.03445v3 (27 May 2020), Section 4.1, Theorem 1, p. 21, <https://arxiv.org/abs/1911.03445v3>.
