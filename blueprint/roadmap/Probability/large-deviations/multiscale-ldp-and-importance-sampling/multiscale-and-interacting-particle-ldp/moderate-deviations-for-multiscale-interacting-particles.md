# Moderate deviations principle for multiscale weakly interacting particles

Intermediate between central-limit fluctuations ($N^{-1/2}$) and full large deviations ($O(1)$), the rescaled signed fluctuation field $Z^N_t = a(N)\sqrt{N}(\mu^{\delta, N}_t - \bar{\mu}_t)$ of a fully coupled multiscale interacting particle system satisfies a moderate deviations principle at speed $a(N)^{-2}$ with a quadratic linearized rate function.

Consider the one-dimensional fully coupled slow–fast weakly interacting particle system $(X^{i, \delta, N}_t, Y^{i, \delta, N}_t)_{i=1}^N$ on $\mathbb{R} \times \mathbb{R}$ with fast scale $\delta = \delta(N) \downarrow 0$ and empirical measure $\mu^{\delta, N}_t = \frac{1}{N}\sum_{i=1}^N \delta_{X^{i, \delta, N}_t}$ converging to the homogenized McKean–Vlasov law flow $\bar{\mu}_t = \mathcal{L}(\bar{X}_t)$. Let $(a(N))_{N \ge 1}$ be a positive moderate-deviation scaling sequence satisfying

$$
a(N) \to 0, \qquad a(N)\sqrt{N} \to \infty, \qquad \text{and } \exists\, \rho \in (0, 1),\; \lambda \in (0, \infty] \text{ such that } a(N)\sqrt{N}\,\delta(N)^\rho \to \lambda
$$

as $N \to \infty$, and define the signed distribution-valued fluctuation process

$$
Z^N_t := a(N)\sqrt{N}\bigl(\mu^{\delta, N}_t - \bar{\mu}_t\bigr), \qquad t \in [0, T],
$$

taking values in $C([0, T], \mathcal{S}_{-r})$ for a sufficiently large weighted dual Schwartz–Sobolev index $r > 11$.

**Theorem (Bezemek–Spiliopoulos multiscale MDP).** Under uniform ellipticity and dissipativity of the fast dynamics, centering, Lions-derivative regularity of the coefficients and auxiliary/doubled Poisson cell correctors (Assumptions A1–A13'), the sequence $(Z^N)_{N \ge 1}$ satisfies the large deviation principle in $C([0, T], \mathcal{S}_{-r})$ at speed $a(N)^{-2}$ with good quadratic rate function

$$
I_{\mathrm{MDP}}(Z) = \inf_{Q \in \mathcal{P}^*(Z)} \frac{1}{2} \int_{\mathbb{R} \times \mathbb{R} \times \mathbb{R}^2 \times [0, T]} (z_1^2 + z_2^2)\, Q(dx\,dy\,dz\,dt),
$$

with $\inf \emptyset = +\infty$ and $I_{\mathrm{MDP}}(Z) := +\infty$ for $Z \in C([0, T], \mathcal{S}_{-r}) \setminus C([0, T], \mathcal{S}_{-w})$ (imposed in Theorem 3.2), where $\mathcal{P}^*(Z)$ collects control measures $Q$ with $(x, t)$-marginal $\bar{\mu}_t(dx)\,dt$ and fast conditional marginal $\pi(dy; x, \bar{\mu}_t)$ under which $Z$ solves the controlled linearized McKean–Vlasov equation (including the linear functional derivatives $\frac{\delta \bar{\gamma}}{\delta m}$ and $\frac{\delta \bar{D}}{\delta m}$). If in addition $\bar{D}(x, \mu) > 0$ for all $x \in \mathbb{R}$ and $\mu \in \mathcal{P}_2(\mathbb{R})$, then $I_{\mathrm{MDP}}(Z)$ equivalently admits the negative-Sobolev quadratic form (Proposition 4.3).

## Depends on

- [Large deviation principle for weakly interacting multiscale particle systems](multiscale-ldp-for-weakly-interacting-particle-systems.md)
- [Large deviation principle at speed $a_N$](../../large-deviation-principle/satisfies-ldpat-speed.md)

## Proof depends on

- [Large deviation principle for weakly interacting multiscale particle systems](multiscale-ldp-for-weakly-interacting-particle-systems.md)
- [Large deviation principle at speed $a_N$](../../large-deviation-principle/satisfies-ldpat-speed.md)

## Expansion

Decompose the Bezemek–Spiliopoulos multiscale MDP into four concrete modules:
1. **Weighted dual Sobolev topology $\mathcal{S}_{-r}$:** formalize the Hilbert–Schmidt embeddings $\mathcal{S}_{-7} \hookrightarrow \mathcal{S}_{-m} \hookrightarrow \mathcal{S}_{-w} \hookrightarrow \mathcal{S}_{-r}$ needed because signed measures are not completely metrizable in weak convergence (Section 2).
2. **Doubled-corrector Poisson equations with Lions measure derivatives:** establish existence, polynomial growth in $y$, and regularity in $(x, \mu)$ of the auxiliary Poisson equations including $\partial_\mu \Phi$ (Section 6 and Appendix 3).
3. **Controlled coupling to auxiliary i.i.d. slow–fast McKean–Vlasov SDEs:** prove tightness of $Z^N$ in $C([0, T], \mathcal{S}_{-r})$ under $a(N)\sqrt{N}\delta(N)^\rho \to \lambda \in (0, \infty]$ via coupling to an intermediate i.i.d. slow–fast McKean–Vlasov system (Section 7).
4. **Laplace lower/upper bounds and negative-Sobolev equivalence:** prove Theorems 3.1–3.2 via the weak-convergence method and establish the Dawson–Gärtner negative-Sobolev representation in Section 4, Proposition 4.3.

## Sources

- Z. W. Bezemek and K. Spiliopoulos, *Moderate deviations for fully coupled multiscale weakly interacting particle systems*, Stoch. Partial Differ. Equ. Anal. Comput. 12 (2024), 1265–1373, Section 1, Theorem 3.1, Theorem 3.2, and Section 4 (Proposition 4.3), [Springer](https://doi.org/10.1007/s40072-023-00301-0), [NSF PAR](https://par.nsf.gov/servlets/purl/10621349).
