# Mite-free equilibria and colony collapse in the brood–adult bee–mite delay model

**Model.** Let $B(t)$, $H(t)$, $M(t)$ be the brood, adult honeybee and *Varroa* mite populations, with brood-to-adult development time $\tau > 0$ and positive parameters $r, K, a, \alpha_b, \alpha_h, c, d_b, d_h, d_m$. For $t > \tau$,

$$\frac{dB}{dt} = \frac{rH^2}{K + H^2} - \alpha_b \frac{B}{a+B} M - d_b B - S(t)\, \frac{r H(t-\tau)^2}{K + H(t-\tau)^2},$$

$$\frac{dH}{dt} = S(t)\, \frac{r H(t-\tau)^2}{K + H(t-\tau)^2} - \alpha_h \frac{H}{a+H} M - d_h H, \qquad \frac{dM}{dt} = c\,\alpha_b \frac{B}{a+B} M - d_m M,$$

where $S(t) = \exp\big(-\int_{t-\tau}^{t} [d_b + \alpha_b M(s)/(a + B(s))]\, ds\big)$ is the probability that an egg laid at $t - \tau$ survives natural death and parasitism to emerge as an adult. Egg production $rH^2/(K+H^2)$ is sigmoidal in the adult workforce. Mites reproduce only on brood. On the first phase $0 < t \le \tau$ the source uses the same equations with the maturation term $S(t)\, rH(t-\tau)^2/(K + H(t-\tau)^2)$ replaced, in both the $B$ and the $H$ equation, by $S(t)\, B_0(t-\tau)$, where $B_0$ is the given brood history. The history is $B(t) = B_0(t)$, $H(t) = H(0)$ and $M(t) = M(0)$ for $t \in [-\tau, 0]$, and the initial conditions are (the source's (4))

$$B(t) = B_0(t) > 0 \ \ (t \in [-\tau, 0]), \qquad H(0) > 0, \qquad M(0) \ge 0, \qquad B_0 \in C([-\tau, 0], [0, \infty)).$$

**Theorem.** For solutions of this two-phase model with initial conditions (4):

1. $B$ and $H$ stay positive for $t > 0$, $M$ stays positive when $M(0) > 0$ (and $M \equiv 0$ when $M(0) = 0$), and $\limsup_{t \to \infty} \big(c(B + H) + M\big) \le cr / \min\{d_b, d_h, d_m\}$; hence $\limsup_{t \to \infty} (B + H + M) \le \max\{c, 1\}\, r / \min\{d_b, d_h, d_m\}$. (The source's Theorem 3.1 prints the bound $\limsup (B + H + M) \le cr / \min\{d_b, d_h, d_m\}$, which its proof gives only for $c \ge 1$. For $c < 1$ it can fail: with the source's Fig. 2 values $\tau = 21$, $r = 1500$, $K = 9.5\cdot10^7$, $d_b = 0.051$, $d_h = 0.0121$, $\alpha_b = 0.024$, $a = 8050$, and with $c = 0.1$, $d_m = 1$, clause 3 gives a locally asymptotically stable $E_2$ with $B_2^* + H_2^* \approx 58366$, so solutions converging to $E_2$ have $\limsup (B + H + M) \approx 58366$, while $cr / \min\{d_b, d_h, d_m\} \approx 12397$.)
2. The colony-extinction equilibrium $E_{000} = (0,0,0)$ always exists and is always locally asymptotically stable.
3. If $d_h < r e^{-d_b \tau} / (2\sqrt{K})$ there are two mite-free equilibria $E_i = (B_i^*, H_i^*, 0)$, $i = 1,2$, with

$$H_{1,2}^* = \frac{r e^{-d_b \tau}}{2 d_h}\left(1 \mp \sqrt{1 - \Big(\frac{2 d_h e^{d_b \tau}}{r}\Big)^2 K}\right), \qquad B_i^* = \frac{1 - e^{-d_b \tau}}{d_b}\, \frac{r (H_i^*)^2}{K + (H_i^*)^2}.$$

$E_1$ (smaller colony) is always unstable. $E_2$ is locally asymptotically stable if $d_m > c\alpha_b B_2^*/(a + B_2^*)$ and unstable if $d_m < c\alpha_b B_2^*/(a + B_2^*)$.
4. If $d_h > r e^{-d_b \tau}/(2\sqrt{K})$ and $d_m > c\alpha_b$, then $E_{000}$ is globally asymptotically stable: the colony collapses from every initial state satisfying (4).

## Expansion

On $M = 0$ the adult equation at equilibrium reads $e^{-d_b\tau} r H^2/(K + H^2) = d_h H$, i.e. $d_h H^2 - r e^{-d_b\tau} H + d_h K = 0$, which has two positive roots exactly when $r e^{-d_b \tau} > 2 d_h \sqrt{K}$. The sigmoidal recruitment makes the origin stable (a strong Allee effect) and the smaller root a saddle threshold. Mites invade the healthy colony $E_2$ exactly when their per-capita birth rate on its brood, $c\alpha_b B_2^*/(a + B_2^*)$, exceeds their death rate $d_m$. Since $e^{-d_b\tau}$ decreases in $\tau$, a long development delay can remove the mite-free equilibria altogether and drive the colony to collapse.

## Sources

- K. Messan, M. Rodriguez Messan, J. Chen and G. DeGrandi-Hoffman, "Population dynamics of Varroa mite and honeybee: Effects of parasitism with age structure and seasonality", arXiv:2003.12089 (2020), Section 2 (model), Section 3, Theorems 3.1, 3.2 and 3.3, <https://doi.org/10.48550/arXiv.2003.12089>.
