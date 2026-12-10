# Positive equilibrium of the stem cell model

This page asks when the distributed-delay model of resting pluripotent stem cells has a positive steady state, and what the value of that steady state is.

**Model.** The resting pluripotent stem cell density $x(t)$ satisfies

$$x'(t)=-\bigl(\delta+\beta(x(t))\bigr)x(t)+\frac{2}{\tau-\tau_{\min}}\int_{\tau_{\min}}^{\tau}\beta(x(t-r))\,x(t-r)\,dr,$$

where $\delta>0$ is the loss rate by death and differentiation, cells re-enter the cell cycle at the Hill rate $\beta(x)=\beta_0\theta^n/(\theta^n+x^n)$, and the cell-cycle duration is uniformly distributed on $[\tau_{\min},\tau]$; each dividing cell returns two daughters. Here $\beta_0>0$ is the maximal re-entry rate, $\theta$ is the resting density at which $\beta$ changes fastest, and $n$ describes the sensitivity of $\beta$ to changes in the resting density. An equilibrium is a constant solution $x(t)\equiv x^*$.

**Proposition.** A positive equilibrium exists iff $\beta_0>\delta>0$, and then $x^*=\theta(\beta_0/\delta-1)^{1/n}$.

## Sources

- M. Adimy, F. Crauste, S. Ruan, "Stability and Hopf bifurcation in a mathematical model of pluripotent stem cell dynamics", arXiv:0904.2491 (2009), Proposition 2.1, <https://doi.org/10.48550/arXiv.0904.2491>.
