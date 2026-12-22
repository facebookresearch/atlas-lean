# Slow manifold of the Michaelis–Menten system at low enzyme concentration

**Setting.** Let $k_1 > 0$, $k_b \ge 0$ and $k_2 > 0$ be the rate constants of the [Michaelis–Menten mass-action system](../michaelis-menten-kinetics-and-the-quasi-steady-s/is-solution.md), let $K_M = (k_b + k_2)/k_1 > 0$ be the [Michaelis constant](../michaelis-menten-kinetics-and-the-quasi-steady-s/michaelis-constant.md), and let the total enzyme be $e_0 = \varepsilon e_0^*$ with $e_0^* > 0$ fixed and $\varepsilon > 0$. With the [enzyme conservation](../michaelis-menten-kinetics-and-the-quasi-steady-s/enzyme-conservation.md) $e = e_0 - c$, the substrate $s$ and the scaled complex $c^* = c/\varepsilon$ satisfy

$$\dot s = \varepsilon \bigl(-k_1 e_0^* s + (k_1 s + k_b)\, c^*\bigr), \qquad \dot c^* = k_1 e_0^* s - (k_1 s + k_b + k_2)\, c^*,$$

a slow–fast system as on the [Fenichel's first theorem](persistence-of-normally-hyperbolic-critical-manifolds.md) page, with fast variable $c^*$ and slow variable $s$. Fix $S > 0$. The critical manifold over $[0, S]$ is the arc

$$M_0 = \Bigl\{(s, c^*) : 0 \le s \le S,\ c^* = \frac{e_0^* s}{K_M + s}\Bigr\}$$

of the [quasi-steady-state manifold](../michaelis-menten-kinetics-and-the-quasi-steady-s/complex-rate-eq-zero-iff.md), where the right-hand side of the fast equation vanishes.

**Theorem.**

1. $M_0$ is normally hyperbolic and attracting: at every point of $M_0$ the derivative of the fast right-hand side with respect to $c^*$ is $-(k_1 s + k_b + k_2) \le -(k_b + k_2) < 0$.
2. There is $\varepsilon_0 > 0$ such that for every $\varepsilon \in (0, \varepsilon_0)$ the system has a slow manifold $M_\varepsilon = \{(s, p_\varepsilon(s)) : 0 \le s \le S\}$ that is diffeomorphic to $M_0$, lies within distance $O(\varepsilon)$ of $M_0$ as $\varepsilon \to 0$, and is locally invariant under the flow.
3. In the slow time $\tau = \varepsilon t$ the flow on $M_\varepsilon$ is $ds/d\tau = -k_1 e_0^* s + (k_1 s + k_b)\, p_\varepsilon(s)$, and as $\varepsilon \to 0$ it tends to the Michaelis–Menten equation

    $$\frac{ds}{d\tau} = -\frac{k_2 e_0^* s}{K_M + s}.$$

## Depends on

- [Solution of the Michaelis–Menten mass-action system](../michaelis-menten-kinetics-and-the-quasi-steady-s/is-solution.md)
- [Enzyme conservation](../michaelis-menten-kinetics-and-the-quasi-steady-s/enzyme-conservation.md)
- [Michaelis constant](../michaelis-menten-kinetics-and-the-quasi-steady-s/michaelis-constant.md)
- [Quasi-steady-state manifold](../michaelis-menten-kinetics-and-the-quasi-steady-s/complex-rate-eq-zero-iff.md)
- [Fenichel's first theorem: persistence of normally hyperbolic critical manifolds](persistence-of-normally-hyperbolic-critical-manifolds.md)

## Proof depends on

- [Fenichel's first theorem: persistence of normally hyperbolic critical manifolds](persistence-of-normally-hyperbolic-critical-manifolds.md)
- [Quasi-steady-state manifold](../michaelis-menten-kinetics-and-the-quasi-steady-s/complex-rate-eq-zero-iff.md)

## Remarks

Other pages state these related results. The [Tikhonov and Anosov theorems](../speed-coefficient-model-reduction/tikhonov-and-anosov-theorems-for-quasi-steady-state-reduction.md) give the convergence of solutions to the reduced flow on finite time intervals, and [Rigorous QSSA](../michaelis-menten-kinetics-and-the-quasi-steady-s/abs-sub-reduced-le.md) bounds the substrate error by a constant times $e_0$. The [first-order approximation of the slow manifold](first-order-approximation-of-the-slow-manifold.md) page states a first-order approximation of slow manifolds in a coordinate-free setting.

## Sources

- C. Lax and S. Walcher, "Singular perturbations and scaling", *Discrete and Continuous Dynamical Systems, Series B* 25(1) (2020), 1–29 (not read; unverified), <https://doi.org/10.3934/dcdsb.2019170>; arXiv:1807.03107v2 (4 October 2018), equation (2.7) and Example 1 (pp. 4–5) for the scaled system and the reduced equation, and Example 4 (pp. 12–13) for the derivative $-(k_1 s + k_{-1} + k_2) < 0$ of the same fast part (the source writes $k_{-1}$ for $k_b$), <https://arxiv.org/abs/1807.03107v2>.
- F. G. Heineken, H. M. Tsuchiya and R. Aris, "On the mathematical status of the pseudo-steady state hypothesis of biochemical kinetics", *Mathematical Biosciences* 1 (1967), 95–113 (not read; unverified), for the reduction of the scaled system to the Michaelis–Menten equation, which Lax and Walcher (arXiv:1807.03107v2, p. 4) credit to them. <https://doi.org/10.1016/0025-5564(67)90029-6>
- G. Hek, "Geometric singular perturbation theory in biological practice", *Journal of Mathematical Biology* 60 (2010), 347–386, Theorem 2 (p. 354) and equation (2.1) (p. 355), applied here to the system above. <https://doi.org/10.1007/s00285-009-0266-7>
- J. Eilertsen and S. Schnell, "The quasi-steady-state approximations revisited: Timescales, small parameters, singularities, and normal forms in enzyme kinetics", *Mathematical Biosciences* 325 (2020), 108339 (not read; unverified), <https://doi.org/10.1016/j.mbs.2020.108339>; arXiv:1911.03445v3 (27 May 2020), Section 3.2 (pp. 16–17, equations (43)–(45)), which states, in the scaling $\bar s = s/s_0$, $\bar c = c/(\varepsilon_{SS} s_0)$ with small parameter $\varepsilon_{SS} = e_0/(K_M + s_0)$, that for small $\varepsilon_{SS}$ there is an invariant manifold within distance $O(\varepsilon_{SS})$ of the critical manifold and that the reduced flow is the Michaelis–Menten equation, <https://arxiv.org/abs/1911.03445v3>.
- A. Goeke and S. Walcher, "A constructive approach to quasi-steady state reductions", *Journal of Mathematical Chemistry* 52(10) (2014), 2596–2626, Sections 2–3 (not read; unverified). <https://doi.org/10.1007/s10910-014-0402-5>
