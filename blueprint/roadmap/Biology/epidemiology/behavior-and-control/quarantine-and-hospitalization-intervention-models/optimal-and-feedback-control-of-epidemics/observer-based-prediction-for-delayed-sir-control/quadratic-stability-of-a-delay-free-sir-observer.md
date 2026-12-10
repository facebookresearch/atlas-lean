# Quadratic stability of a delay-free SIR observer

This page concerns an observer that reconstructs the susceptible fraction of a normalized SIR model from the measured prevalence when control and measurement are not delayed. It asks how the observer's two gains should be chosen so that the linearized estimation error is stable along every admissible trajectory.

**Setting.** In the normalized SIR model without delays

$$\dot S(t)=-\beta(t)S(t)I(t),\qquad \dot I(t)=\bigl(\beta(t)S(t)-\gamma\bigr)I(t),\qquad y(t)=I(t),$$

$S$ and $I$ are the susceptible and infected fractions, with $S,I\ge0$ and $S+I\le1$. The transmission rate $\beta(t)\in[\beta_{\min},\beta_{\max}]$, with $\beta_{\max}>\beta_{\min}>0$, is set by social distancing. The recovery rate $\gamma>0$ is known, and only the prevalence $y$ is measured.

**Delay-free observer.** With $x_1=\ln I$ and $x_2=S$ the model becomes $\dot x_1=\beta x_2-\gamma$, $\dot x_2=\beta\rho(x)$ with $\rho(x)=-x_2e^{x_1}$, affine in the state in the first equation. For gains $\alpha_1,\alpha_2$, the observer

$$\dot{\breve x}_1=\beta\bigl(\breve x_2+\alpha_1(x_1-\breve x_1)\bigr)-\gamma,\qquad \dot{\breve x}_2=\beta\bigl(\rho(\breve x)+\alpha_2(x_1-\breve x_1)\bigr)$$

gives the estimate $\breve x=(\breve x_1,\breve x_2)$ of $x=(x_1,x_2)$. Its error $\tilde x=x-\breve x$ has, to first order (that is, up to terms of order $\|\tilde x\|^2$), the time-varying error dynamics $\dot{\tilde x}=\beta(t)A(t)\tilde x$ with

$$A(t)=\begin{pmatrix}-\alpha_1&1\\-\alpha_2-S(t)I(t)&-I(t)\end{pmatrix}.$$

These linearized error dynamics are called quadratically stable when one quadratic Lyapunov function $V(\tilde x)=\tilde x^\top P\tilde x$, with $P$ symmetric positive definite, is common to all possible $A(t)$.

**Proposition.** If

$$\alpha_1>\frac{1}{4\sqrt2},\qquad \alpha_2>\frac{\alpha_1^2+1}{4\sqrt2\,\alpha_1-1},$$

then the linearized error dynamics is quadratically stable: one quadratic Lyapunov function works for all admissible $A(t)$, using $S,I\ge0$ and $S+I\le1$ (so $SI\le\tfrac14$).

## Expansion

The logarithmic change of variables makes the output equation linear in the unknown susceptible fraction, so a Luenberger-type gain $(\alpha_1,\alpha_2)$ suffices. Quadratic stability follows by solving the Lyapunov equation for the frozen matrix with $SI$ and $I$ at the extremes of their admissible ranges and checking the cross terms, which gives the explicit gain inequalities.

## Sources

- Fernando Castaños, Sabine Mondié, "Observer‐based predictor for a susceptible‐infectious‐recovered model with delays: An optimal‐control case study", International Journal of Robust and Nonlinear Control 31 (2021), 5118–5133, <https://doi.org/10.1002/rnc.5522>. Published version of arXiv:2010.12106, cited next, which states this result in Section 3.1, Proposition 1.
- S. Mondié, F. Castaños, "Observer-based predictor for a SIR model with delays", arXiv:2010.12106 (2020), Section 3.1 (Delay-free observer), Proposition 1. <https://doi.org/10.48550/arXiv.2010.12106>
