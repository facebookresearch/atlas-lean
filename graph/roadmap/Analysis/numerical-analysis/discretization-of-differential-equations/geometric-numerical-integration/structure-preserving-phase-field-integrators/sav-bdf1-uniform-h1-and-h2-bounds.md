# Uniform $H^1$ and $H^2$ bounds for the SAV-BDF1 scheme

The first-order SAV scheme for $L^2$ and $H^{-1}$ gradient flows with a nonlinearity of controlled polynomial growth stays bounded in $H^1$ for every time step and, for smooth enough initial data, in $H^2$ on every finite time interval, without a global Lipschitz condition on the nonlinearity.

**Setting.** Let $d \in \{1, 2, 3\}$, let $\Omega \subset \mathbb{R}^d$ be a bounded domain with smooth boundary, let $\lambda \ge 0$, let $F \in C^3(\mathbb{R})$ and $g = F'$, and let $E_1[v] = \int_\Omega F(v)\,dx$. Assume that $E_1$ is bounded below; after adding a constant to $F$, which does not change the flows below, $E_1[v] \ge C_0$ for every admissible $v$, with a constant $C_0 > 0$. The free energy is

$$
E[v] = \int_\Omega \Bigl(\frac{\lambda}{2} v^2 + \frac{1}{2} |\nabla v|^2\Bigr)\,dx + E_1[v],
$$

with chemical potential $\mu = -\Delta u + \lambda u + g(u)$. The $L^2$ gradient flow is $u_t = -\mu$, with periodic, homogeneous Dirichlet ($u = 0$) or homogeneous Neumann ($\partial_{\boldsymbol n} u = 0$) boundary conditions; the $H^{-1}$ gradient flow is $u_t = \Delta \mu$, with periodic or homogeneous Neumann ($\partial_{\boldsymbol n} u = \partial_{\boldsymbol n} \mu = 0$) boundary conditions. For periodic conditions, $\Omega$ is instead a box $(0, L_1) \times \dots \times (0, L_d)$, not a domain with smooth boundary, and all functions are $L_i$-periodic in $x_i$; the source lists periodic conditions in (1.4) without describing the periodic domain, and this description is this page's reading. The initial datum $u^0$ satisfies the boundary condition imposed on $u$: it is periodic, vanishes on $\partial\Omega$ (Dirichlet), or, when $u^0 \in H^3$ or $H^4$, satisfies $\partial_{\boldsymbol n} u^0 = 0$ (Neumann, either flow; for $u^0 \in H^1$ the Neumann condition imposes nothing); the source assumes only $u^0 \in H^1$, $H^3$ or $H^4$, and this compatibility condition is this page's addition. Take $\lambda > 0$ for the $L^2$ flow with periodic or Neumann conditions, and $\lambda \ge 0$ otherwise. The source also allows $\lambda = 0$ for those $L^2$ flows when a maximum principle holds (footnote 1, p. 2896) and derives (1) below (its (2.9)) from the energy law (1.8), which for $\lambda = 0$ controls $\nabla u^n$ and $r^n$ but not the mean value of $u^n$; requiring $\lambda > 0$ there is this page's restriction.

Growth conditions on $g$, for some constant $C$, each a hypothesis only where a statement below names it ((G2) is used only for the $H^{-1}$ flow):

- (G1) $|g'(x)| < C(|x|^p + 1)$ for all $x \in \mathbb{R}$, with $p > 0$ arbitrary if $d = 1, 2$ and $0 < p < 4$ if $d = 3$;
- (G2) $|g''(x)| < C(|x|^{p'} + 1)$ for all $x \in \mathbb{R}$, with $p' > 0$ arbitrary if $d = 1, 2$ and $0 < p' < 3$ if $d = 3$.

For a time step $\Delta t > 0$, the SAV-BDF1 scheme (the scheme of [SAV-BDF1 unconditional modified energy stability](sav-bdf1-unconditional-energy-stability.md) with $\mathcal{L} = -\Delta + \lambda$ and $\mathcal{G} = I$ or $\mathcal{G} = -\Delta$, the shifted $E_1$ here playing the role of the shifted energy $E_1 + C_0$ of that page) starts from $u^0$ and $r^0 = \sqrt{E_1[u^0]}$ and, writing $E_1^n = E_1[u^n]$, finds $(u^{n+1}, \mu^{n+1}, r^{n+1})$ under the same boundary conditions from

$$
\frac{u^{n+1} - u^n}{\Delta t} = -\mu^{n+1} \ \ (L^2 \text{ flow}) \quad \text{or} \quad \frac{u^{n+1} - u^n}{\Delta t} = \Delta \mu^{n+1} \ \ (H^{-1} \text{ flow}),
$$

$$
\mu^{n+1} = -\Delta u^{n+1} + \lambda u^{n+1} + \frac{r^{n+1}}{\sqrt{E_1^n}}\, g(u^n), \qquad r^{n+1} - r^n = \frac{1}{2\sqrt{E_1^n}} \int_\Omega g(u^n)\,(u^{n+1} - u^n)\,dx.
$$

The source does not write out $r^0$; the starting value $r^0 = \sqrt{E_1[u^0]}$, the value of the auxiliary variable at $u^0$, is this page's reading.

**(1) Uniform $H^1$ bound.** If $g$ satisfies (G1) and $u^0 \in H^1(\Omega)$, so that the initial energy is finite, there is a constant $M$, depending only on $\Omega$, $u^0$, $\lambda$ and the fixed potential $F$ (its shift and its growth constants included), such that for every $\Delta t > 0$ and every $n \ge 0$

$$
\|u^n\|_{H^1} + |r^n| \le M.
$$

**(2) $H^2$ bound for the $H^{-1}$ flow.** If $g$ satisfies (G1) and (G2) and $u^0 \in H^4(\Omega)$, then for every $T > 0$, every $\Delta t > 0$ and every integer $n \ge 0$ with $n \Delta t \le T$,

$$
\|\Delta u^n\|^2 + \frac{\Delta t}{2} \sum_{k=0}^{n} \|\Delta^2 u^k\|^2 \le C(M)(T + 1) + \|\Delta u^0\|^2 + \Delta t\, \|\Delta^2 u^0\|^2 .
$$

**(3) $H^2$ bound for the $L^2$ flow with periodic or Neumann conditions.** If $g$ satisfies (G1) and $u^0 \in H^3(\Omega)$, then for every $T > 0$, every $\Delta t > 0$ and every integer $n \ge 0$ with $n \Delta t \le T$,

$$
\|\Delta u^n\|^2 + \frac{\Delta t}{2} \sum_{k=0}^{n} \|\nabla \Delta u^k\|^2 \le C(M)(T + 1) + \|\Delta u^0\|^2 + \Delta t\, \|\nabla \Delta u^0\|^2 .
$$

Here $\|\cdot\|$ is the $L^2(\Omega)$ norm, $M$ is the constant of (1), and $C(M)$ depends only on $M$, $\Omega$, $u^0$, $\lambda$ and the fixed potential $F$ (its shift, its growth constants and the lower bound $C_0$ of $E_1$ included); in particular it does not depend on $\Delta t$, $n$ or $T$. No condition on $\Delta t$ is needed.

## Depends on

- [SAV-BDF1 unconditional modified energy stability](sav-bdf1-unconditional-energy-stability.md)
- [Scalar Auxiliary Variable (SAV) reformulation of gradient flows](scalar-auxiliary-variable-sav-reformulation.md)

## Proof depends on

- [SAV-BDF1 unconditional modified energy stability](sav-bdf1-unconditional-energy-stability.md)
- Sobolev embeddings, Agmon's inequality and interpolation inequalities between Sobolev spaces, as used in the source's Lemma 2.3 (R. Temam, *Infinite-Dimensional Dynamical Systems in Mechanics and Physics*, 2nd ed., Applied Mathematical Sciences 68, Springer, 1997, Chapter II, Sections 1.4 and 2.1 (not read; unverified), cited by the source).

## Remarks

The source's claims beyond the statement above. The source derives (1) from the discrete energy law of the scheme (Section 1, (1.8), and Section 2.1, (2.9)). It proves (2) (Lemma 2.4) from a bound on $\|\nabla g(u)\|$ and $\|\Delta g(u)\|$ by fractional powers of higher norms of $u$ (Lemma 2.3), and states that the proof of (3) (Lemma 2.7) is essentially the same, leaving it to the reader; it states (3) also for homogeneous Dirichlet conditions, which this page leaves out. With these bounds it proves convergence of the scheme as $\Delta t \to 0$, without error rates, for the piecewise constant and piecewise linear interpolants of $(u^n, r^n)$ (Section 3): for the $H^{-1}$ flow under the hypotheses of (2), strongly in $L^2(0, T; H^{4-\epsilon})$ (Theorem 3.1); for the $L^2$ flow with (G1) and $u^0 \in H^3$, strongly in $L^2(0, T; H^{3-\epsilon})$ (Theorem 3.2); and for the $L^2$ flow with only $u^0 \in H^1$, under (G1) and $F'' \ge -c_1$ for a constant $c_1 > 0$, strongly in $L^2(0, T; H^{1-\epsilon})$ (Theorem 3.3).

## Sources

- [J. Shen and J. Xu, *Convergence and Error Analysis for the Scalar Auxiliary Variable (SAV) Schemes to Gradient Flows*, SIAM J. Numer. Anal. 56(5) (2018), 2895–2912](https://doi.org/10.1137/17m1159968), Section 1 ((1.2)–(1.4) with footnote 1, and the shift of $E_1$ after (1.5), p. 2896; scheme (1.7), energy law (1.8)), Section 2 (conditions (2.6) and (2.7), bound (2.9), Lemmas 2.4 and 2.7), Section 3 (Theorems 3.1–3.3).
