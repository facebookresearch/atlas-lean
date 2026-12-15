# Computer-assisted contraction and sign change for the periodic FitzHugh-Nagumo pulse

Fix $\epsilon=1/100$, $\gamma=5$, $a=1/10$, $\ell=128$, $\rho=\log(1+2^{-10})$, and $\delta=2^{-60}$. Use the spaces and operators of the [Fixed-point reduction for periodic FitzHugh-Nagumo travelling pulses](periodic-pulse-fixed-point-reduction-fitzhugh-nagumo.md). Write $B_s(q)=\{g\in\mathcal{F}_0:\Vert g-q\Vert<s\}$; the norm of a derivative is its operator norm.

With the displayed definition $\mathcal{N}'_c=\mathbb{P}\mathcal{N}_c$, the scalar $Q(\mathcal{N}'_c(g),p_1)$ vanishes identically. Thus the sign-change clause of the following transcribed lemma is incompatible with that definition.

Lemma 2.1. There exist two Fourier polynomials $p_0, p_1$, an open interval $J$, and two constants $c_0 = 0.4703363082\ldots$ and $R > 0$, such that: for every $g \in B_R(p_0)$ there exists a unique $\bar g \in J$ such that $\varphi = g + \bar g$ satisfies (2.2); $(c, g) \mapsto \mathcal{N}_c(g)$ is differentiable on an open neighborhood of $I \times B_R(p_0)$ where $I = [c_0 - \delta, c_0 + \delta]$; $c \mapsto Q(\mathcal{N}'_c(g), p_1)$ changes sign on $I$ for every $g \in B_r(p_0)$; and there exist a continuous linear operator $A$ on $\mathcal{F}_0$ and positive constants $K, r, \varepsilon$ with $\varepsilon + Kr < r$ and $\|A\|r \le R$ such that
(2.14) $\|\mathcal{M}_c(0)\| < \varepsilon$, $\|D\mathcal{M}_c(h)\| < K$, $h \in B_r(0)$.

## Depends on

- [Fixed-point reduction for periodic FitzHugh-Nagumo travelling pulses](periodic-pulse-fixed-point-reduction-fitzhugh-nagumo.md)

## Expansion

1. Verify the interval-arithmetic estimates of Section 5 establishing Eq. (2.14) and the sign change of Q(N'_c(g), p_1) on I.

## Sources

- G. Arioli and H. Koch, Existence and stability of traveling pulse solutions of the FitzHugh–Nagumo equation, Nonlinear Anal. 113 (2015), 51–70, Section 2.1, Lemma 2.1 and Eq. (2.14), PDF p. 6. <https://doi.org/10.1016/j.na.2014.09.023>
