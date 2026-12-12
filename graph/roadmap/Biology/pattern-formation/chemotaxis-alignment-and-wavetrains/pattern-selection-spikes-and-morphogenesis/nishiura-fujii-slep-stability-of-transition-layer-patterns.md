# Nishiura-Fujii SLEP theorem on stability of singularly perturbed transition-layer (mesa) patterns

Singularly perturbed transition-layer (mesa) steady states of one-dimensional activator–inhibitor systems are stable for small layer width; the singular limit eigenvalue problem reduces the critical spectrum to a computable limit problem.

Let $\varepsilon > 0$, $\tau > 0$, $D > 0$ and consider $\varepsilon\tau u_t = \varepsilon^2 u_{xx} + f(u, v)$, $v_t = Dv_{xx} + g(u, v)$ on $(0, 1)$ with Neumann data, where $f, g$ are smooth, the nullcline $f = 0$ is S-shaped with outer branches $u = h_\pm(v)$ on which $f_u < 0$, $f_v < 0$, $g_u > 0$, $g_v < 0$, and $J(v) = \int_{h_-(v)}^{h_+(v)} f(s, v)\,ds$ has a simple zero $v^*$ with $J'(v^*) \ne 0$. Let $(u^\varepsilon, v^\varepsilon)$ be a Mimura–Tabata–Hosono layer solution with finitely many interior layers.

**Theorem (Nishiura–Fujii 1987).** Under the hypotheses above there is $\varepsilon_0 > 0$ such that for $0 < \varepsilon < \varepsilon_0$ the spectrum of the linearization at $(u^\varepsilon, v^\varepsilon)$ in $L^2(0,1)^2$ lies in a half-plane

$$
\sigma(L^\varepsilon) \subset \{ \lambda \in \mathbb{C} : \operatorname{Re}\lambda \le -c\,\varepsilon \}, \qquad c > 0 \text{ independent of } \varepsilon,
$$

so the layer solution is asymptotically stable. The critical eigenvalues are of order $\varepsilon$ and converge, after rescaling, to the eigenvalues of a limiting (SLEP) problem whose real parts are negative under the stated sign conditions.

## Depends on

None.

## Proof depends on

- [Mimura-Tabata-Hosono theorem on multiple transition-layer steady states of Neumann activator-inhibitor problems](mimura-tabata-hosono-transition-layer-steady-states.md)
- [Courant–Fischer min–max, lower-bound form](../../../../Analysis/operator-theory/eigenvalue-inequalities/courant-fischer-min-max-theorem/exists-unit-ge-of-submodule.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Layer solutions and the structure of the linearized operator
2. Singular limit eigenvalue problem: asymptotics of critical eigenvalues as epsilon tends to zero
3. Negativity of the limiting eigenvalues and asymptotic stability

## Sources

- [Y. Nishiura and H. Fujii, *Stability of Singularly Perturbed Solutions to Systems of Reaction-Diffusion Equations*, SIAM J. Math. Anal. 18 (1987), 1726-1770](https://doi.org/10.1137/0518124)
