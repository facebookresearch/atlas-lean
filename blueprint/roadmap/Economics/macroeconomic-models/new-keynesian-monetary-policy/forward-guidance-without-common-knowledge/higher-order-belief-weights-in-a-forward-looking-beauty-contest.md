# Higher-order belief weights in a forward-looking beauty contest

Let $\alpha, \gamma > 0$, put $\delta = \gamma + \alpha$ and $p = \alpha/\delta \in (0, 1)$, and fix a horizon $T \ge 1$. Let $V$ be a real vector space, $\Theta \in V$, and $\bar E : V \to V$ a linear map (the average expectation
operator, the same at all dates $t \le T - 1$). Define $a_T = \Theta$ and, for $t = T-1, \dots, 0$, the source's (16):

$$a_t = \gamma^{T-t}\,\bar E\,\Theta + \alpha\sum_{k=1}^{T-t}\gamma^{k-1}\,\bar E\,a_{t+k} .$$

1. *Belief representation* (Lemma 2). $a_0 = \sum_{h=1}^T\chi_{h,T}\,\bar E^h\Theta$ for weights $\chi_{h,T} > 0$.
2. *Complete information* (Lemma 1). If $\bar E^h\Theta = \bar E\Theta$ for all $h \ge 1$, then $a_0 = \delta^T\bar E\Theta$.
3. *Horizon shifts weight to higher orders* (Theorem 2). For $1 \le h \le T$, the share $s_{h,T}/s_{T,T}$ with $s_{h,T} = \sum_{r=1}^h\chi_{r,T}$ is strictly decreasing in $T \ge h$
    and tends to $0$ as $T \to \infty$.

4. *Attenuation and the horizon effect* (Theorem 1(ii)–(iii), conditional). Suppose now that $V$ is a space of square-integrable random variables with $\operatorname{var}(\bar E\Theta) > 0$, and let

    $$\beta_h = \frac{\operatorname{cov}(\bar E^h\Theta, \bar E\Theta)}{\operatorname{var}(\bar E\Theta)},\qquad \phi_T = \frac{\operatorname{cov}(a_0, \bar E\Theta)}{\operatorname{var}(\bar E\Theta)} .$$

    Then

    $$\frac{\phi_T}{\delta^T} = \sum_{h=1}^T\frac{\chi_{h,T}}{\delta^T}\beta_h .$$

    If, as the source's Proposition 3 asserts for incomplete information, $\beta_1 = 1$ and $(\beta_h)_{h\ge1}$ is strictly decreasing with values in $(0, 1]$, then $\phi_T/\delta^T < 1$ for every $T \ge 2$ (and $= 1$ for
    $T = 1$), and $\phi_T/\delta^T$ is strictly decreasing in $T$.

In the source, $a_t$ is the aggregate action (for instance aggregate spending), $\Theta$ the fundamental in period $T$ (for instance the real interest rate the central bank announces), and $\bar E$ the cross-sectional
average of individual expectations, which under its Assumption 1 (no learning before $T$) is the same at all $t \le T-1$. The coefficients $\gamma$ and $\alpha$ are its partial- and general-equilibrium effects, and $\delta^T$ is
the complete-information response $\phi^*_T$. The source states Lemma 2 with positive weights $\chi_{h,T}$.
Proposition 3 (that $\beta_h$ is in $(0, 1)$ and strictly decreasing for $h \ge 2$ under incomplete information) is taken as a hypothesis in part 4; the source's Proposition 4 (the limit) is stated on [consensus and the long-horizon limit](consensus-and-the-long-horizon-limit.md). Its
application to the New Keynesian model (Sections III and V) and its relaxation of Assumption 1 are not stated here.

## Depends on

None.

## Proof depends on

- [Chebyshev's inequality](../../../../Probability/moments/chebyshev-s-inequality/meas-ge-le-variance-div-sq.md)

## Sources

- G.-M. Angeletos and C. Lian, "Forward guidance without common knowledge", *American Economic Review* 108(9):2477–2512, 2018, <https://doi.org/10.1257/aer.20161996>, Section IV.B–C, equations (14)–(21), Lemmas 1–2, Theorems 1–2 and Proposition 3 (pp.2492–2497).
