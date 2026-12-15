# Computer-assisted contraction and sign change for the periodic FitzHugh-Nagumo pulse

Fix $\epsilon = 1/100$, $\gamma = 5$, $a = 1/10$, $\ell = 128$, $\rho = \log(1 + 2^{-10})$, and $\delta = 2^{-60}$. In the spaces and operators of the [fixed-point reduction for periodic FitzHugh-Nagumo travelling pulses](periodic-pulse-fixed-point-reduction-fitzhugh-nagumo.md), write $B_s(q) = \{g \in \mathcal{F}_0 : \lVert g - q \rVert < s\}$ and let $\lVert \cdot \rVert$ on linear operators denote the operator norm.

There exist two Fourier polynomials $p_0, p_1 \in \mathcal{F}_0$, an open interval $J$, and constants $c_0 = 0.4703363082\ldots$ and $R > 0$ such that: for every $g \in B_R(p_0)$ there exists a unique $\bar g \in J$ for which $\varphi = g + \bar g$ satisfies $\langle \gamma f(\varphi) - \varphi \rangle = 0$; the map $(c, g) \mapsto \mathcal{N}_c(g)$ is differentiable on an open neighborhood of $I \times B_R(p_0)$ where $I = [c_0 - \delta, c_0 + \delta]$; there exist a continuous linear operator $A$ on $\mathcal{F}_0$ and positive constants $K, r, \varepsilon$ satisfying $\varepsilon + Kr < r$ and $\lVert A \rVert r \le R$ such that $c \mapsto Q(\mathcal{N}_c(g), p_1)$ changes sign on $I$ for every $g \in B_r(p_0)$ and the quasi-Newton map $\mathcal{M}_c$ satisfies

$$\lVert \mathcal{M}_c(0) \rVert < \varepsilon, \qquad \lVert D\mathcal{M}_c(h) \rVert < K, \qquad h \in B_r(0).$$

## Depends on

- [Fixed-point reduction for periodic FitzHugh-Nagumo travelling pulses](periodic-pulse-fixed-point-reduction-fitzhugh-nagumo.md)

## Expansion

- Verify the Section 5 computer-assisted interval-arithmetic bounds establishing $\lVert \mathcal{M}_c(0) \rVert < \varepsilon$, $\lVert D\mathcal{M}_c(h) \rVert < K$ on $B_r(0)$, and the sign change of $c \mapsto Q(\mathcal{N}_c(g), p_1)$ on $I$.

## Sources

- G. Arioli and H. Koch, *Existence and stability of traveling pulse solutions of the FitzHugh–Nagumo equation*, Nonlinear Anal. 113 (2015), 51–70, Section 2.1, Lemma 2.1 and Eq. (2.14), <https://doi.org/10.1016/j.na.2014.09.023>.
- Source misprint note: Lemma 2.1 on p. 6 prints $Q(\mathcal{N}'_c(g), p_1)$ where $Q(\mathcal{N}_c(g), p_1)$ is required because $\mathcal{N}'_c = \mathbb{P}\mathcal{N}_c$ satisfies $Q(\mathcal{N}'_c(g), p_1) \equiv 0$.
