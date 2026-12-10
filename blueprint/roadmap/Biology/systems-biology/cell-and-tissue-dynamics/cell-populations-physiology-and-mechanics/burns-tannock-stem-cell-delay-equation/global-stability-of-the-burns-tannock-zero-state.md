# Global stability of the Burns–Tannock zero state

This page is about the zero steady state of the Burns–Tannock delay differential equation for resting hematopoietic stem cells. It asks when the stem cell population dies out, so that every nonnegative solution goes to zero, and the zero state is stable.

**Model.** The concentration $Q(t)\ge0$ of resting ($G_0$) hematopoietic stem cells obeys the delay differential equation

$$Q'(t)=-\big(\kappa+\beta(Q(t))\big)Q(t)+A\,\beta\big(Q(t-\tau)\big)Q(t-\tau),\qquad \beta(Q)=f\frac{\theta^s}{\theta^s+Q^s},\qquad A=2e^{-\gamma\tau},$$

where cells enter the cycle at the decreasing Hill rate $\beta$ (maximal rate $f$, half-effect level $\theta$, Hill coefficient $s$), differentiate at rate $\kappa$, die by apoptosis at rate $\gamma$ during a cell cycle of duration $\tau$, and double at mitosis. All parameters are positive.

**Steady states.** A steady state is a constant solution $Q(t)\equiv Q$. Steady states solve $[(A-1)\beta(Q)-\kappa]Q=0$. The equation defines a dynamical system on the phase space $C([-\tau,0],[0,\infty))$ of continuous nonnegative initial functions on $[-\tau,0]$. A steady state is globally asymptotically stable if it is stable and every solution with an initial function in this phase space tends to it as $t\to\infty$.

**Theorem.** The trivial state $Q=0$ always exists and is globally asymptotically stable if $\kappa>f(A-1)$.

## Depends on

- [Well-posedness of the Burns–Tannock model](well-posedness-of-the-burns-tannock-model.md)

## Proof depends on

None.

## Sources

- D. C. De Souza and A. R. Humphries, *Dynamics of a mathematical hematopoietic stem-cell population model*, arXiv:1712.08308 (2017), Section 2, steady-state analysis preceding Section 2.1 (statement credited there to Mackey 1994). <https://doi.org/10.48550/arXiv.1712.08308>
