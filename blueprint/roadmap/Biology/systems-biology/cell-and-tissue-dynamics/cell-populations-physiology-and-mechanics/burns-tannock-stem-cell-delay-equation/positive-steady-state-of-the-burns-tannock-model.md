# Positive steady state of the Burns–Tannock model

This page is about the constant positive solutions of the Burns–Tannock delay differential equation for resting hematopoietic stem cells. It asks when such a steady state exists, whether it is unique, what its value is, and how that value depends on the parameters of the model.

**Model.** The concentration $Q(t)\ge0$ of resting ($G_0$) hematopoietic stem cells obeys the delay differential equation

$$Q'(t)=-\big(\kappa+\beta(Q(t))\big)Q(t)+A\,\beta\big(Q(t-\tau)\big)Q(t-\tau),\qquad \beta(Q)=f\frac{\theta^s}{\theta^s+Q^s},\qquad A=2e^{-\gamma\tau},$$

where cells enter the cycle at the decreasing Hill rate $\beta$ (maximal rate $f$, half-effect level $\theta$, Hill coefficient $s$), differentiate at rate $\kappa$, die by apoptosis at rate $\gamma$ during a cell cycle of duration $\tau$, and double at mitosis. All parameters are positive.

**Steady states.** A steady state is a constant solution $Q(t)\equiv Q$. Steady states solve $[(A-1)\beta(Q)-\kappa]Q=0$. A positive steady state is denoted $Q^*$.

**Proposition.** A positive steady state exists, and is then unique, iff $\kappa<f(A-1)$, equivalently $\gamma\tau<\ln\frac{2f}{\kappa+f}$, in which case $Q^*=\theta\Big[\frac{f(A-1)}{\kappa}-1\Big]^{1/s}$, and $Q^*$ decreases in each of $\kappa$, $\gamma$ and $\tau$, tending to $0$ as the inequality becomes equality.

## Expansion

The steady-state formula follows from $\beta(Q^*)=\kappa/(A-1)$ and monotonicity of $\beta$.

## Depends on

None.

## Proof depends on

None.

## Sources

- D. C. De Souza and A. R. Humphries, *Dynamics of a mathematical hematopoietic stem-cell population model*, arXiv:1712.08308 (2017), Section 2, steady-state analysis preceding Section 2.1. <https://doi.org/10.48550/arXiv.1712.08308>
