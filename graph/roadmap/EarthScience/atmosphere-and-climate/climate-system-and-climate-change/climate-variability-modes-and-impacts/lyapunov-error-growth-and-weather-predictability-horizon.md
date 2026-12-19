# Lyapunov error growth and logarithmic weather predictability horizon

If an initial forecast error grows exponentially at a positive rate until it reaches a saturation level, the time at which it saturates is the logarithm of the saturation-to-initial error ratio divided by the growth rate, so improving initial precision by a factor buys only an additive gain in forecast range.

Let $\delta : [0, \infty) \to (0, \infty)$ be a continuous measure of forecast error (for example a norm of the difference between two trajectories), with initial value $\delta(0) = \delta_0 > 0$, and let $\Delta_{\mathrm{sat}} > \delta_0$ be its saturation level, the typical distance between two randomly chosen states of the climate (attractor). Define the predictability horizon $t_p = \inf\{t \ge 0 : \delta(t) \ge \Delta_{\mathrm{sat}}\}$.

**Theorem.** Suppose there are rates $0 < \lambda_- \le \lambda_+$ with $\delta_0 e^{\lambda_- t} \le \delta(t) \le \delta_0 e^{\lambda_+ t}$ for all $t \in [0, t_p]$ (for all $t \ge 0$ if the threshold is never reached). Then $t_p$ is finite and

$$
\frac{1}{\lambda_+}\ln\frac{\Delta_{\mathrm{sat}}}{\delta_0} \le t_p \le \frac{1}{\lambda_-}\ln\frac{\Delta_{\mathrm{sat}}}{\delta_0} .
$$

In particular, for pure exponential growth $\delta(t) = \delta_0 e^{\lambda t}$ with $\lambda > 0$,

$$
t_p = \frac{1}{\lambda}\ln\frac{\Delta_{\mathrm{sat}}}{\delta_0}, \qquad t_p(\delta_0/m) = t_p(\delta_0) + \frac{\ln m}{\lambda} \quad (m > 1),
$$

so reducing the initial error by a factor $m$ extends the horizon only by $\ln m/\lambda$, and $t_p \to \infty$ only logarithmically as $\delta_0 \to 0^+$.

Proof sketch: let $t_- = \lambda_-^{-1}\ln(\Delta_{\mathrm{sat}}/\delta_0)$. If $t_p > t_-$ (including $t_p = \infty$), the lower envelope applies at $t_-$ and gives $\delta(t_-) \ge \delta_0 e^{\lambda_- t_-} = \Delta_{\mathrm{sat}}$, contradicting the definition of $t_p$; so $t_p \le t_-$ is finite. Since $\delta$ is continuous and $\delta(0) = \delta_0 < \Delta_{\mathrm{sat}}$, the first hitting time satisfies $\delta(t_p) = \Delta_{\mathrm{sat}}$, and the upper envelope at $t_p$ gives $\Delta_{\mathrm{sat}} \le \delta_0 e^{\lambda_+ t_p}$, that is $t_p \ge \lambda_+^{-1}\ln(\Delta_{\mathrm{sat}}/\delta_0)$. The pure case has $\lambda_- = \lambda_+ = \lambda$, and the shift formula is $\ln(m\Delta_{\mathrm{sat}}/\delta_0) = \ln m + \ln(\Delta_{\mathrm{sat}}/\delta_0)$.

Interpretation: for a chaotic flow such as the [Lorenz 1963 system](lorenz-1963-convection-system-and-bifurcation-thresholds.md), infinitesimal errors in the tangent (linearized) regime grow on average at the maximal Lyapunov exponent, which sets $\lambda$, provided the initial perturbation has a component along the most unstable direction (a generic perturbation does; for the linear flow $\operatorname{diag}(e^t, e^{-t})$ a perturbation along the second axis decays despite the positive maximal exponent); the bounds above express the theorem when the growth rate fluctuates between $\lambda_-$ and $\lambda_+$. Lorenz (1969) showed that in flows with many scales, where errors at smaller scales grow faster and pass upscale, the horizon can stay bounded as $\delta_0 \to 0$, a stronger limit than this single-rate estimate. Kalnay discusses how operational forecast error growth is measured and how ensembles sample it.

## Depends on

- [Lorenz 1963 convection system and pitchfork–Hopf bifurcation thresholds](lorenz-1963-convection-system-and-bifurcation-thresholds.md)

## Proof depends on

None.

## Sources

- E. N. Lorenz, The predictability of a flow which possesses many scales of motion, Tellus 21 (1969), 289–307, [DOI:10.3402/tellusa.v21i3.10086](https://doi.org/10.3402/tellusa.v21i3.10086)
- E. Kalnay, Atmospheric Modeling, Data Assimilation and Predictability, Cambridge University Press (2003), Chapter 6, [DOI:10.1017/CBO9780511802270](https://doi.org/10.1017/CBO9780511802270)
