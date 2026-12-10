# Hopf bifurcation for normal human parameters

This page applies the delay analysis of the distributed-delay stem cell model to parameter values for normal human blood production. It asks at which maximal cell-cycle duration the equilibrium loses stability, and with what period the population then oscillates.

**Model.** The resting pluripotent stem cell density $x(t)$ satisfies

$$x'(t)=-\bigl(\delta+\beta(x(t))\bigr)x(t)+\frac{2}{\tau-\tau_{\min}}\int_{\tau_{\min}}^{\tau}\beta(x(t-r))\,x(t-r)\,dr,$$

where $\delta>0$ is the loss rate by death and differentiation, cells re-enter the cell cycle at the Hill rate $\beta(x)=\beta_0\theta^n/(\theta^n+x^n)$, and the cell-cycle duration is uniformly distributed on $[\tau_{\min},\tau]$; each dividing cell returns two daughters. Here $\beta_0>0$ is the maximal re-entry rate, $\theta$ is the resting density at which $\beta$ changes fastest, and $n$ describes the sensitivity of $\beta$ to changes in the resting density. When $\beta_0>\delta>0$ the model has the positive equilibrium $x^*=\theta(\beta_0/\delta-1)^{1/n}$.

A bifurcation value is a value $\tau_c$ of the maximal cell-cycle duration $\tau$ at which a Hopf bifurcation occurs at $x^*$, and the bifurcating periodic solution is the periodic solution of the model that appears at $\tau=\tau_c$. The unit $\mathrm{d}$ is the day.

**Theorem.** Take $\tau_{\min}=0$. For $\delta=0.05\,\mathrm{d}^{-1}$, $\beta_0=1.77\,\mathrm{d}^{-1}$ and $n=3$ there is a unique bifurcation value $\tau_c\approx18$ days, beyond which $x^*$ is unstable; the bifurcating periodic solution has period close to $46$ days, the time scale of periodic hematological diseases.

## Sources

- M. Adimy, F. Crauste, S. Ruan, "Stability and Hopf bifurcation in a mathematical model of pluripotent stem cell dynamics", arXiv:0904.2491 (2009), Corollary 4.1, <https://doi.org/10.48550/arXiv.0904.2491>.
