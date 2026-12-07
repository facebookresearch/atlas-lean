# Delay-independent stability below threshold one

This page asks when the positive equilibrium of the distributed-delay stem cell model is stable for every maximal cell-cycle duration, in the case where the quantity $n(\beta_0-\delta)/\beta_0$ is at most one.

**Model.** The resting pluripotent stem cell density $x(t)$ satisfies

$$x'(t)=-\bigl(\delta+\beta(x(t))\bigr)x(t)+\frac{2}{\tau-\tau_{\min}}\int_{\tau_{\min}}^{\tau}\beta(x(t-r))\,x(t-r)\,dr,$$

where $\delta>0$ is the loss rate by death and differentiation, cells re-enter the cell cycle at the Hill rate $\beta(x)=\beta_0\theta^n/(\theta^n+x^n)$, and the cell-cycle duration is uniformly distributed on $[\tau_{\min},\tau]$; each dividing cell returns two daughters. Here $\beta_0>0$ is the maximal re-entry rate, $\theta$ is the resting density at which $\beta$ changes fastest, and $n$ describes the sensitivity of $\beta$ to changes in the resting density. When $\beta_0>\delta>0$ the model has the positive equilibrium $x^*=\theta(\beta_0/\delta-1)^{1/n}$.

**Theorem.** Take $\tau_{\min}=0$. If $n(\beta_0-\delta)/\beta_0\le1$, then $x^*$ is locally asymptotically stable for every $\tau$.

## Expansion

Linearizing at $x^*$ with $\tau_{\min}=0$ gives a characteristic equation of the form $\lambda+\delta+\beta^*=2\beta^*\frac{1-e^{-\lambda\tau}}{\lambda\tau}$, where $\beta^*=\frac{d}{dx}(\beta(x)x)|_{x^*}$. Delay-independent stability holds when the right-hand side cannot balance the left for real frequencies.

## Sources

- M. Adimy, F. Crauste, S. Ruan, "Stability and Hopf bifurcation in a mathematical model of pluripotent stem cell dynamics", arXiv:0904.2491 (2009), Theorem 3.2, <https://doi.org/10.48550/arXiv.0904.2491>.
