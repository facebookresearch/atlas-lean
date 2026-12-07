# Determinacy in the Markov-switching New Keynesian model

Let $\beta \in (0, 1)$, $\kappa > 0$, $\sigma > 0$, $\alpha_1, \alpha_2, \gamma_1, \gamma_2 \ge 0$, and let $P = (p_{ij})$ be a $2\times2$ stochastic matrix. In the source's New Keynesian model with a Markov-switching
policy rule $i_t = \alpha(s_t)\pi_t + \gamma(s_t)x_t$, write the model in state-contingent form: on a filtered probability space, $z_t = (\pi_{1t}, x_{1t}, \pi_{2t}, x_{2t})$ collects inflation and output in each policy regime, $E_t$ is the
expectation given information at $t$ excluding the current regime, and $u_t = (u^S_t, u^D_t)$ are bounded adapted shocks. The source's equations (82)–(83) read, for $i = 1, 2$,

$$\pi_{it} = \beta\sum_jp_{ij}E_t\pi_{j,t+1} + \kappa x_{it} + u^S_t,\qquad x_{it} = \sum_jp_{ij}E_tx_{j,t+1} - \sigma^{-1}\Bigl(\alpha_i\pi_{it} + \gamma_ix_{it} - \sum_jp_{ij}E_t\pi_{j,t+1}\Bigr) + u^D_t .$$

Call an adapted sequence $z_t$ with $\sup_t\|z_t\|_\infty < \infty$ satisfying these equations a *bounded solution*. With

$$A_i = \begin{pmatrix}1 & -\kappa\\ \sigma^{-1}\alpha_i & 1 + \sigma^{-1}\gamma_i\end{pmatrix},\qquad D = \begin{pmatrix}\beta & 0\\ \sigma^{-1} & 1\end{pmatrix},$$

let $M$ be the $4\times4$ matrix with $2\times2$ blocks $M_{ij} = p_{ij}A_i^{-1}D$.

1. *Reduced form.* $\det A_i = 1 + \sigma^{-1}(\gamma_i + \kappa\alpha_i) > 0$, and $z_t$ satisfies the equations if and only if $z_t = ME_tz_{t+1} + Qu_t$, where $Q$ stacks the blocks $A_1^{-1}$ and $A_2^{-1}$.
2. *Determinacy.* For every bounded shock process there is exactly one bounded solution if and only if the spectral radius $\rho(M)$ is less than $1$. In that case
    the solution is

    $$z_t = \sum_{k\ge0}M^kQ\,E_tu_{t+k} .$$

*Proof.*

- *Part 1.* Collecting the regime-$i$ terms dated $t$ on the left gives, with $\zeta_{it} = (\pi_{it}, x_{it})$,

    $$A_i\zeta_{it} = D\sum_jp_{ij}E_t\zeta_{j,t+1} + u_t,$$

    and $A_i$ is invertible.

- *Sufficiency.* If $\rho(M) < 1$, then $\|M^k\| \le cr^k$ for some $c$ and $r < 1$, so the series converges and is bounded, and it satisfies $z_t = ME_tz_{t+1} + Qu_t$ by the tower
    property. The difference $w$ of two bounded solutions satisfies $w_t = M^nE_tw_{t+n}$ for all $n$, and the right side tends to $0$, so $w = 0$.

- *Necessity.* If $\rho(M) \ge 1$, let $Mv = \lambda v$ with $|\lambda| \ge 1$ and $v \in \mathbb C^4 \setminus \{0\}$, and choose $c \in \{1, i\}$ with $\operatorname{Re}(cv) \ne 0$. Then $w_t = \operatorname{Re}(c\lambda^{-t}v)$ is a bounded,
    nonzero, deterministic sequence with $w_t = Mw_{t+1}$, and adding it to any bounded solution gives another, so a bounded solution is not unique. $\square$

The source states in its Appendix B that the determinacy argument of its Fisherian model applies directly to this model, and that a unique bounded
solution requires all four roots inside the unit circle; this page writes out the reduced form and the argument. The solution concept is the source's
bounded state-contingent one, under which the minimum-state-variable solution is the bounded solution; the source notes that under the weaker
requirement of mean-square stability other stationary solutions can exist, as argued by Farmer, Waggoner and Zha. The determinacy regions and the
undetermined-coefficient solutions of Section II and Appendix B are not stated here.

## Depends on

None.

## Proof depends on

- [Tower property of conditional expectation](../../../../Probability/foundations/conditional-expectation/tower-property/tower-property.md)

## Sources

- T. Davig and E. M. Leeper, "Generalizing the Taylor principle", *American Economic Review* 97(3):607–635, 2007, <https://doi.org/10.1257/aer.97.3.607>, Appendix A, the closing paragraph on boundedness and stationarity, and Appendix B, equations (78)–(90) and the determinacy paragraph (pp.631–632).
