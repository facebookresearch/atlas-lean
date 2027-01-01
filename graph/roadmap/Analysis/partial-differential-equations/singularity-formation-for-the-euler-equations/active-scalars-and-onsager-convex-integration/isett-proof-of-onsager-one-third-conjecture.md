# Isett's convex-integration proof of Onsager's 1/3 conjecture

For every Hölder exponent $0 < \beta < 1/3$, there exist nontrivial compactly supported in time $C^\beta$ weak solutions of the three-dimensional periodic incompressible Euler equations, and, by Buckmaster–De Lellis–Székelyhidi–Vicol, solutions with any prescribed smooth positive energy profile, for example a strictly decreasing one.

**Theorem (Isett; Buckmaster–De Lellis–Székelyhidi–Vicol).** Let $\beta \in (0, 1/3)$ and $T > 0$.

1. **Non-uniqueness and compact support in time (Isett 2018, Theorem 1):** There exists a nonzero weak solution $(v, p)$ of the three-dimensional incompressible Euler equations on $\mathbb{T}^3 \times \mathbb{R}$ with $v \in C^\beta_{t,x}(\mathbb{T}^3 \times \mathbb{R})$ and $p \in C^{2\beta}_{t,x}(\mathbb{T}^3 \times \mathbb{R})$ whose support in time is compact (so $v(\cdot, t) \equiv 0$ outside a bounded time interval, violating energy conservation).
2. **Prescribed dissipative energy profile (Buckmaster–De Lellis–Székelyhidi–Vicol 2019, Theorem 1.1):** For any smooth strictly positive function $e : [0, T] \to (0, \infty)$ (in particular, strictly decreasing energy profiles corresponding to admissible dissipative solutions), there exists a weak solution $v \in C^\beta(\mathbb{T}^3 \times [0, T]; \mathbb{R}^3)$ of the three-dimensional incompressible Euler equations satisfying

$$
\int_{\mathbb{T}^3} |v(x, t)|^2 \, dx = e(t) \qquad \text{for all } t \in [0, T].
$$

## Depends on

- [Convex-integration Reynolds-stress reduction step and 1/3 regularity scaling](convex-integration-reynolds-stress-reduction-step.md)

## Proof depends on

- [Convex-integration Reynolds-stress reduction step and 1/3 regularity scaling](convex-integration-reynolds-stress-reduction-step.md)

## Expansion

For the prescribed-energy construction follow Buckmaster–De Lellis–Székelyhidi–Vicol (2019, §2.2). Rescale the energy to initialize the iteration at $(v_0,p_0,\mathring R_0)=(0,0,0)$, and apply Proposition 2.1 repeatedly. In this outline write $\beta$ for the **iteration** exponent and take $0<\beta''<\beta'<\beta<1/3$, with $\beta''$ the exponent desired in the theorem. Interpolation between the $C^0$ and $C^1$ increment bounds (2.12) in space gives convergence in $C^0_t C^{\beta'}_x$. Time regularity requires the equation as well. Pass to the limit with $\mathring R_q\to0$ and $\int|v_q|^2\to e(t)$.

- **Independent analytic input.** Prove that if $(v,p)$ is a weak solution of the three-dimensional incompressible Euler equations on $\mathbb T^3\times[0,T]$, then for every $\Gamma>0$ the pair $(\Gamma v(x,\Gamma t),\Gamma^2p(x,\Gamma t))$ is a weak solution of the same equations on $\mathbb T^3\times[0,T/\Gamma]$.
- **Independent analytic input.** Prove that for a smooth compactly supported mollifier $\psi$ on $\mathbb R^3$ with $\int\psi=1$ and $\psi_\ell(x)=\ell^{-3}\psi(x/\ell)$, and for $0<\beta'<1$, there is a constant $C$ such that $\|f*\psi_\ell-f\|_{C^0}\le C\,\|f\|_{C^{\beta'}}\,\ell^{\beta'}$ for every $f\in C^{\beta'}(\mathbb T^3)$ and every $\ell\in(0,1]$.
- **Independent analytic input.** Prove that, with $\psi_\ell$ as above, for $0<\beta'<1$, $k\in\{0,1\}$ and $0\le\varepsilon<1$ with $k+\varepsilon>\beta'$, there is a constant $C$ such that $\|f*\psi_\ell\|_{C^{k+\varepsilon}}\le C\,\|f\|_{C^{\beta'}}\,\ell^{\beta'-k-\varepsilon}$ for every $f\in C^{\beta'}(\mathbb T^3)$ and every $\ell\in(0,1]$.
- **Independent analytic input.** Prove that for $0<\varepsilon<1$ there is a constant $C$ such that $\|\nabla u\|_{C^\varepsilon}\le C\,\|F\|_{C^{1+\varepsilon}}$ for all smooth $u:\mathbb T^3\to\mathbb R$ and $F:\mathbb T^3\to\mathbb R^{3\times3}$ with $-\Delta u=\operatorname{div}\operatorname{div}F$ and $\int_{\mathbb T^3}u\,dx=0$.
- **Independent analytic input.** Prove that if $(v,p)$ is a weak solution of the three-dimensional incompressible Euler equations on $\mathbb T^3\times[0,T]$ with $v\in C^0_tC^{\beta'}_x$ for some $0<\beta'<1$ and $\int_{\mathbb T^3}p\,dx=0$ at every time, and $\tilde v_q=v*\psi_{2^{-q}}$ is the mollification in space with $\psi_\ell$ as above, then for every $\varepsilon>0$ there is a constant $C_\varepsilon$, independent of $v$, $p$ and $q$, with $\|\partial_t\tilde v_q\|_{C^0}\le C_\varepsilon\,\|v\|_{C^0_tC^{\beta'}_x}^2\,2^{q(1+\varepsilon-\beta')}$ for every integer $q\ge0$.
- **Independent analytic input.** Prove that under the hypotheses of the previous target $v\in C^{\beta''}(\mathbb T^3\times[0,T])$ for every $0<\beta''<\beta'$. The argument that Buckmaster et al. (2017, arXiv:1701.08678v1, §2.2, (2.15)–(2.16), pp. 5–6) give for the constructed velocity uses only these hypotheses.
- Where that paper relies on the first four inputs without proving them (§2.2): the rescaling is stated on p. 4; the mollification error is (2.15), p. 5; the bounds for the mollified tensor and, through Schauder estimates, for the pressure gradient enter on p. 5 before (2.16).
- For the constructed velocity $v$, use the dyadic approximation $\tilde v_q=v*\psi_{2^{-q}}$ and $\|\tilde v_q-v\|_{C^0}\lesssim 2^{-q\beta'}$. Smooth the Euler equation, estimating the smoothed tensor $(v\otimes v)*\psi_{2^{-q}}$ and its associated pressure. For sufficiently small $\varepsilon>0$, obtain $\|\partial_t\tilde v_q\|_{C^0}\lesssim_\varepsilon \|v\|_{C^0_t C^{\beta'}_x}^2 2^{q(1+\varepsilon-\beta')}$ (Buckmaster et al., 2017, §2.2, (2.15)–(2.16), p. 5). These are applications to this velocity, not citations for the general lemmas above.
- Choose $\varepsilon$ so that $\beta'/(1+\varepsilon)>\beta''$. For a short time increment $h$, balance the two bounds by choosing $2^{-q(1+\varepsilon)}$ comparable to $|h|$. This yields the required time Hölder estimate and hence joint $C^{\beta''}$ regularity (compare §2.2, pp. 5–6).
- Prove that if $v_q\to v$ uniformly on $\mathbb T^3\times[0,T]$ and $0\le e(t)-\int_{\mathbb T^3}|v_q(x,t)|^2\,dx\le\delta_{q+1}$ for every $q$ and $t$, with $\delta_q\to0$, then $\int_{\mathbb T^3}|v(x,t)|^2\,dx=e(t)$ for every $t\in[0,T]$ (Buckmaster et al., 2017, arXiv:1701.08678v1, §2.2, p. 6).

## Sources

- P. Isett, *A proof of Onsager's conjecture*, Ann. of Math. (2) 188(3) (2018), 871–963, Theorem 1, [DOI:10.4007/annals.2018.188.3.4](https://doi.org/10.4007/annals.2018.188.3.4) (preprint: [arXiv:1608.08301](https://arxiv.org/abs/1608.08301)).
- T. Buckmaster, C. De Lellis, L. Székelyhidi Jr., and V. Vicol, *Onsager's conjecture for admissible weak solutions*, Commun. Pure Appl. Math. 72(2) (2019), 229–274, Theorem 1.1 and Section 2.2, [DOI:10.1002/cpa.21781](https://doi.org/10.1002/cpa.21781) (preprint: [arXiv:1701.08678](https://arxiv.org/abs/1701.08678)).
- arXiv:1701.08678v1 (2017), read; published as T. Buckmaster, C. De Lellis, L. Székelyhidi Jr. and V. Vicol, Comm. Pure Appl. Math. 72(2) (2019), 229–274.
