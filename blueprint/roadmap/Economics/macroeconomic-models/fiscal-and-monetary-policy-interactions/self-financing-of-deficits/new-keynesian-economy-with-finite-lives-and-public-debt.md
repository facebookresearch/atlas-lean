# New Keynesian economy with finite lives and public debt

Households survive each period with probability $\omega \in (0, 1]$ (perpetual youth with actuarially fair annuities and a
social fund equalizing steady-state wealth across cohorts) and discount at $\beta$; firms are Calvo price setters with
linear technology; the government issues one-period nominal debt with steady-state real value $D_{ss} \ge 0$ and levies a
proportional income tax $\tau_y \in [0, 1)$ plus lump-sum taxes; monetary policy keeps the real rate fixed ($r_t = 0$). In
deviations from a zero-inflation steady state ($y_t$ output, $\pi_t$ inflation, $d_t$ real debt over $Y_{ss}$, $\varepsilon_t$ an i.i.d.
mean-zero deficit shock), the model is the following log-linear system, which the source derives from these
microfoundations and which this page takes as given:

$$y_t = F_1(d_t + \varepsilon_t) + F_2\,\mathbb{E}_t\Bigl[(1 - \beta\omega)\sum_{k\ge0}(\beta\omega)^k y_{t+k}\Bigr],\qquad
F_1 = \frac{(1-\beta\omega)(1-\omega)(1-\tau_d)}{1-\omega(1-\tau_d)},\quad F_2 = 1 - \frac{(1-\omega)\tau_y}{1-\omega(1-\tau_d)},$$

$$\pi_t = \kappa y_t + \beta\mathbb{E}_t[\pi_{t+1}],\qquad
d_{t+1} = \beta^{-1}\bigl(d_t + \varepsilon_t - \tau_d(d_t + \varepsilon_t) - \tau_y y_t\bigr) - \frac{D_{ss}}{Y_{ss}}\bigl(\pi_{t+1} - \mathbb{E}_t[\pi_{t+1}]\bigr),$$

with $d_0 = -\frac{D_{ss}}{Y_{ss}}\pi_0$ and $\kappa \ge 0$. These use the *baseline fiscal rule* $t_t = \tau_y y_t + \tau_d(d_t + \varepsilon_t) - \varepsilon_t$,
$\tau_d \in (0, 1)$. The *delayed-adjustment rule* instead sets $t_0 = \tau_y y_0 - \varepsilon_0$, $t_t = \tau_y y_t$ for $1 \le t \le H - 1$, and
$t_t = d_t$ for $t \ge H$, with no deficit shocks after date $0$. An *equilibrium* is a stochastic path $(y_t, \pi_t, d_t)_{t\ge0}$ that is
*bounded* and satisfies these equations, the initial condition and the no-Ponzi condition
$\mathbb{E}_t[\lim_{k\to\infty}\beta^kd_{t+k}] = 0$. Here *bounded* means that for every $t$ the expected paths of real debt and output are bounded,

$$\sup_{k\ge0}\bigl(|\mathbb{E}_t[d_{t+k}]| + |\mathbb{E}_t[y_{t+k}]|\bigr) < \infty :$$

the source restricts attention to paths along which the real value of
public debt stays bounded and applies the restriction to the expected dynamics of $(d_t, y_t)$ in its proof of uniqueness. The source calls this
boundedness "in the sense of Blanchard and Kahn (1980)"; that paper was not read for this page.

## Depends on

None.

## Proof depends on

None.

## Sources

- G.-M. Angeletos, C. Lian and C. K. Wolf, "Can deficits finance themselves?", *Econometrica* 92(5):1351–1390, 2024, <https://doi.org/10.3982/ECTA21791>, Sections 2–3: equations (1)–(18), footnote 9 and Definition 1; Supplemental Material, Appendix D.1 (the proof of Proposition 1, equation (D.1) and the sentence after (D.5)).
