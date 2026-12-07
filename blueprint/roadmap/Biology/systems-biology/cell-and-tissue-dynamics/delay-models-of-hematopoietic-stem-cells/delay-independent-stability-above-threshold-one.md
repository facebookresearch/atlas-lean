# Delay-independent stability above threshold one

This page asks whether the positive equilibrium of the distributed-delay stem cell model can stay stable for every maximal cell-cycle duration when the quantity $n(\beta_0-\delta)/\beta_0$ is larger than one but not too large.

**Model.** The resting pluripotent stem cell density $x(t)$ satisfies

$$x'(t)=-\bigl(\delta+\beta(x(t))\bigr)x(t)+\frac{2}{\tau-\tau_{\min}}\int_{\tau_{\min}}^{\tau}\beta(x(t-r))\,x(t-r)\,dr,$$

where $\delta>0$ is the loss rate by death and differentiation, cells re-enter the cell cycle at the Hill rate $\beta(x)=\beta_0\theta^n/(\theta^n+x^n)$, and the cell-cycle duration is uniformly distributed on $[\tau_{\min},\tau]$; each dividing cell returns two daughters. Here $\beta_0>0$ is the maximal re-entry rate, $\theta$ is the resting density at which $\beta$ changes fastest, and $n$ describes the sensitivity of $\beta$ to changes in the resting density. When $\beta_0>\delta>0$ the model has the positive equilibrium $x^*=\theta(\beta_0/\delta-1)^{1/n}$.

**Theorem.** Take $\tau_{\min}=0$ and suppose $1<n(\beta_0-\delta)/\beta_0<\frac{2(1-u_0)}{1-2u_0}$, where $u_0=\min_{x\ge0}\frac{\sin x}{x}\in(-1,0)$. Then $x^*$ is locally asymptotically stable for every $\tau$.

## Expansion

Linearizing at $x^*$ with $\tau_{\min}=0$ gives a characteristic equation of the form $\lambda+\delta+\beta^*=2\beta^*\frac{1-e^{-\lambda\tau}}{\lambda\tau}$, where $\beta^*=\frac{d}{dx}(\beta(x)x)|_{x^*}$; purely imaginary roots $\lambda=i\omega$ lead to the equations $\sin$ and $\cos$ of $\omega\tau$ whose solvability is controlled by the extrema of $\sin x/x$, which is where $u_0$ enters. Delay-independent stability holds when the right-hand side cannot balance the left for real frequencies.

## Sources

- M. Adimy, F. Crauste, S. Ruan, "Stability and Hopf bifurcation in a mathematical model of pluripotent stem cell dynamics", arXiv:0904.2491 (2009), Theorem 3.3, <https://doi.org/10.48550/arXiv.0904.2491>.
