# Generalized-growth model

**Model.** The cumulative number of cases $C(t) > 0$ satisfies

$$C'(t) = r\,C(t)^{p}, \qquad C(0) = C_0 > 0 \qquad \text{(Eq. 1)},$$

with growth rate $r > 0$ and deceleration-of-growth parameter $p \in [0,1]$; $C'(t)$ is the incidence.

**Proposition (explicit solution).**

- If $p = 1$: $C(t) = C_0 e^{rt}$ (exponential growth).
- If $p = 1 - 1/m$ for a positive integer $m$:

$$C(t) = \Big(\frac{r}{m}\,t + A\Big)^{m}, \qquad A = C_0^{\,1/m}, \qquad t \ge 0,$$

a polynomial of degree $m$ in $t$. In particular $p = 0$ ($m = 1$) gives constant incidence $C'(t) = r$ and linear $C(t) = C_0 + rt$; $p = 1/2$ ($m = 2$) gives linear incidence and quadratic $C(t)$, and $p = 2/3$ ($m = 3$) quadratic incidence and cubic $C(t)$.

**Diagnostic.** On a semi-logarithmic scale exponential growth is a straight line, while a downward curvature indicates early sub-exponential growth; systematic, autocorrelated residuals of an exponential fit to early data indicate that the exponential model deviates systematically from the early growth phase.

**Fitting.** Parameters $\Theta = (r, p)$ are estimated by nonlinear least squares, $\hat\Theta = \arg\min_\Theta \sum_{i=1}^{n} w_{t_i}\big(f(t_i,\Theta) - y_{t_i}\big)^2$, with $w_{t_i} \equiv 1$ (ordinary), $w_{t_i} = 1/y_{t_i}$, or exponential-smoothing weights $w_{t_{n-i}} = \alpha(1-\alpha)^{i-1}$, $0 < \alpha < 1$, that favor recent observations.

## Remarks

**The source's version.** Viboud, Simonsen and Chowell write that under exponential growth the cumulative case count $C(t)$ follows $C(t)=C(0)e^{rt}$, and, for their model $C'(t)=rC(t)^p$: $p = 0$ gives constant incidence and a cumulative count rising linearly, and $p = 1$ gives exponential growth (the Malthus equation); values of $p$ strictly between 0 and 1 give sub-exponential, for instance polynomial, growth: with $p = 1/2$ incidence increases linearly and the cumulative count quadratically, and with $p = 2/3$ incidence increases quadratically and the cumulative count like a cubic. For sub-exponential growth ($0 \lt p \lt 1$) they give, after Tolle (2003), the solution as the degree-$m$ polynomial $C(t)=\left(\frac{r}{m}t+A\right)^m$, with $m$ a positive integer, the deceleration-of-growth parameter $p = 1 - 1/m$, and $A=C(0)^{1/m}$, a constant set by the initial condition $C(0)$ (Section 2.2). Their author manuscript calls $m$ a positive number there, rather than a positive integer.

Of the diagnostic, Chowell writes that on a semi-logarithmic plot exponential growth shows itself when the points lie close to a straight line over a run of successive generations of the growth, while a curve that bends downward on that plot points to early sub-exponential growth (Section 2.1.1); and, of residuals, that residuals varying randomly in time suggest that the model fits the data well, whereas systematic departures from the data, such as temporal autocorrelation, show that the model misses them systematically; for the Ebola fit, the GGM fits the data well while the EXPM model shows a systematic misfit in the early phase of growth, as the temporal autocorrelation of its residuals shows (Fig. 3) (Section 6), where GGM is the generalized-growth model and EXPM the exponential growth model. Viboud, Simonsen and Chowell make the same point: on a semi-logarithmic scale, close agreement of the epidemic curve with a straight line over several successive disease generations reveals exponential growth, and a clearly concave curve indicates sub-exponential growth (Section 1).

## Expansion

Fitting the model to the first 15 weeks of the 2014–16 Ebola epidemic in Sierra Leone, the source obtains $r = 0.81$ and $p = 0.48$, i.e. polynomial early growth, while the exponential model leaves autocorrelated residuals.

Derived here, not stated in the sources: for every $0 \le p < 1$, not only for $p = 1 - 1/m$ with $m$ an integer, the function $C(t) = \big(C_0^{\,1-p} + (1-p)\,r\,t\big)^{1/(1-p)}$, $t \ge 0$, is the solution of Eq. 1: for $p \lt 1$ separating variables, $C^{-p}\,dC = r\,dt$ integrates to $C^{1-p}/(1-p) = rt + C_0^{1-p}/(1-p)$, which gives it. Its base is at least $C_0^{\,1-p} \gt 0$, $C(0) = C_0$, and $C'(t) = r\big(C_0^{\,1-p} + (1-p)\,r\,t\big)^{p/(1-p)} = r\,C(t)^{p}$; since $C \mapsto r\,C^{p}$ is locally Lipschitz on $(0, \infty)$ and $C(t) \ge C_0$, no other solution exists. With $m = 1/(1-p)$ it is $\big(\frac{r}{m}\,t + C_0^{\,1/m}\big)^{m}$, the source's polynomial when $m$ is an integer. For $0 \lt p \lt 1$, $C(t)$ grows like $t^{1/(1-p)}$ and the incidence like $t^{p/(1-p)}$. Writing it as $C(t) = C_0\big(1 + (1-p)\,r\,t\,C_0^{\,p-1}\big)^{1/(1-p)}$ shows that it tends to $C_0 e^{rt}$ as $p \to 1$.

Derived here, not stated in the sources: for $0 \le p \lt 1$ the solution above gives $\log C(t) = \frac{1}{1-p}\log\big(C_0^{\,1-p} + (1-p)\,r\,t\big)$, whose second derivative in $t$ is $-(1-p)\,r^2\big(C_0^{\,1-p} + (1-p)\,r\,t\big)^{-2} \lt 0$, so $\log C$ is strictly concave. The log-incidence $\log C'(t) = \log r + p\log C(t)$ is therefore strictly concave for $0 \lt p \lt 1$, and constant, equal to $\log r$, at $p = 0$. At $p = 1$ both $\log C(t) = \log C_0 + rt$ and $\log C'(t) = \log(rC_0) + rt$ are straight lines.

## Sources

- G. Chowell, "Fitting dynamic models to epidemic outbreaks with quantified uncertainty: A primer for parameter uncertainty, identifiability, and forecasts", Infectious Disease Modelling 2(3) (2017) 379–398, Sections 2.1.1, 5–6, Eq. 1, <https://doi.org/10.1016/j.idm.2017.08.001> (PMC5726591).
- C. Viboud, L. Simonsen and G. Chowell, "A generalized-growth model to characterize the early ascending phase of infectious disease outbreaks", Epidemics 15 (2016) 27–37, Sections 1 and 2.2, <https://doi.org/10.1016/j.epidem.2016.01.002> (PMC4903879); author manuscript NIHMS756643.
