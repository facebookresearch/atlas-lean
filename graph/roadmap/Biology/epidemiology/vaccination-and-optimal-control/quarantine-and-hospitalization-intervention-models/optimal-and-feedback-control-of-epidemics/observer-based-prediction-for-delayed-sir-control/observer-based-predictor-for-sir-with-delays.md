# Observer-based predictor for an SIR model with delayed control and measurement

**Problem.** In the normalized SIR model

$$\dot S(t)=-\beta(t-h_1)S(t)I(t),\qquad \dot I(t)=\bigl(\beta(t-h_1)S(t)-\gamma\bigr)I(t),\qquad y(t)=I(t-h_2),$$

the transmission rate $\beta(t)\in[\beta_{\min},\beta_{\max}]$, with $\beta_{\max}>\beta_{\min}>0$, is set by social distancing that takes effect after a known delay $h_1$, and only the prevalence, delayed by a known $h_2$, is measured; $\gamma>0$ is known. The goal is to reconstruct and predict $(S,I)$ from the history of $y$, so that a state-feedback distancing policy can be applied without the chattering caused by delays.

**Delay-free observer.** With $x_1=\ln I$ and $x_2=S$ the model becomes $\dot x_1=\beta x_2-\gamma$, $\dot x_2=\beta\rho(x)$ with $\rho(x)=-x_2e^{x_1}$, affine in the state in the first equation. The observer

$$\dot{\breve x}_1=\beta\bigl(\breve x_2+\alpha_1(x_1-\breve x_1)\bigr)-\gamma,\qquad \dot{\breve x}_2=\beta\bigl(\rho(\breve x)+\alpha_2(x_1-\breve x_1)\bigr)$$

has, to first order, time-varying error dynamics $\dot{\tilde x}=\beta(t)A(t)\tilde x$ with

$$A(t)=\begin{pmatrix}-\alpha_1&1\\-\alpha_2-S(t)I(t)&-I(t)\end{pmatrix}.$$

**Proposition.** If

$$\alpha_1>\frac{1}{4\sqrt2},\qquad \alpha_2>\frac{\alpha_1^2+1}{4\sqrt2\,\alpha_1-1},$$

then the linearized error dynamics is quadratically stable: one quadratic Lyapunov function works for all admissible $A(t)$, using $S,I\ge0$ and $S+I\le1$ (so $SI\le\tfrac14$).

**Predictor.** With $h=h_1+h_2$, the predictor is (the source's (6))

$$\frac{d}{dt}\hat S(t)=-\beta(t)\Big(\hat S(t)\hat I(t)-\alpha_2\ln\frac{y(t)}{\hat I(t-h)}\Big),\qquad \frac{d}{dt}\hat I(t)=\Big(\beta(t)\hat S(t)-\gamma+\beta(t)\alpha_1\ln\frac{y(t)}{\hat I(t-h)}\Big)\hat I(t),$$

so that $\hat S(t-h_1),\hat I(t-h_1)$ estimate $S(t),I(t)$, with error variables (the source's (7))

$$\tilde x_1(t)=\ln\frac{I(t)}{\hat I(t-h_1)},\qquad \tilde x_2(t)=S(t)-\hat S(t-h_1).$$

These satisfy $\dot{\tilde x}(t)=\beta(t-h_1)\big[A_0(t)\tilde x(t)+A_1\tilde x(t-h)+G(t,\tilde x(t))\tilde x(t)\big]$ with

$$A_0(t)=\begin{pmatrix}0&1\\-S(t)I(t)&-I(t)\end{pmatrix},\qquad A_1=\begin{pmatrix}-\alpha_1&0\\-\alpha_2&0\end{pmatrix},\qquad G(t,\tilde x)=\begin{pmatrix}0&0\\-S(t)I(t)\dfrac{e^{-\tilde x_1}+\tilde x_1-1}{\tilde x_1}&-I(t)\big(e^{-\tilde x_1}-1\big)\end{pmatrix}.$$

Since $\beta\ge\beta_{\min}>0$, the time change $\tau=g(t)=\int_0^t\beta(s-h_1)\,ds$ is strictly increasing and invertible, and the error $\varepsilon(\tau)=\tilde x(g^{-1}(\tau))$ obeys (the source's (15))

$$\dot\varepsilon(\tau)=B_0(\tau)\varepsilon(\tau)+B_1\varepsilon(\tau-\eta(\tau))+H(\tau,\varepsilon(\tau))\varepsilon(\tau),\qquad B_0(\tau)=A_0(g^{-1}(\tau)),\quad B_1=A_1,\quad H(\tau,\varepsilon)=G(g^{-1}(\tau),\varepsilon),$$

with the time-varying delay $\eta(\tau)=\tau-g(g^{-1}(\tau)-h)$, which satisfies $\beta_{\min}h\le\eta(\tau)\le\beta_{\max}h=\bar\eta$; the term $H(\tau,\varepsilon)\varepsilon$ is of higher order. While the state stays in the rectangle $[0,1]\times[0,\bar I]$ ($S\in[0,1]$, $I\in[0,\bar I]$, where $0<\bar I\le1$ bounds $I$ along the trajectory; the source takes $\bar I$ at least its ICU threshold $I_{\max}$), $B_0(\tau)$ lies in the polytope (the source's (16))

$$B_0(\tau)\in\operatorname{Co}\{C_1,C_2,C_3\},\qquad C_1=\begin{pmatrix}0&1\\0&0\end{pmatrix},\quad C_2=\begin{pmatrix}0&1\\0&-\bar I\end{pmatrix},\quad C_3=\begin{pmatrix}0&1\\-\bar I&-\bar I\end{pmatrix}.$$

For $2\times2$ matrices $C,P,R,S,P_2,P_3$ (here $S$ is a matrix of the functional below, not the susceptible fraction), let (the source's (20), with $\star$ the entries that make the matrix symmetric)

$$Q(C;P,R,S,P_2,P_3)=\begin{pmatrix}C^{\mathsf T}P_2+P_2^{\mathsf T}C+S-R&P-P_2^{\mathsf T}+C^{\mathsf T}P_3&0&P_2^{\mathsf T}B_1+R\\ \star&-P_3-P_3^{\mathsf T}+\bar\eta^2R&0&P_3^{\mathsf T}B_1\\ \star&\star&-(S+R)&R\\ \star&\star&\star&-2R\end{pmatrix}.$$

**Theorem (predictor).** If there exist $2\times2$ matrices $P>0$, $R\ge0$, $S\ge0$, $P_2,P_3$ satisfying the linear matrix inequalities

$$Q(C_i;P,R,S,P_2,P_3)<0,\qquad i=1,2,3,$$

built from the Lyapunov–Krasovskii functional $V=\varepsilon^\top P\varepsilon+\int_{\tau-\bar\eta}^\tau\varepsilon^\top S\varepsilon+\bar\eta\int_{-\bar\eta}^0\int_{\tau+\theta}^\tau\dot\varepsilon^\top R\dot\varepsilon$ with the descriptor method, then the trivial solution of the predictor error system (15) is (locally) asymptotically stable: the derivative of $V$ is negative definite only in a neighbourhood of the origin, because the term $H(\tau,\varepsilon)\varepsilon$ contributes $O(\|E\|^3)$, with $E(\tau)=\big(\varepsilon(\tau),\dot\varepsilon(\tau),\varepsilon(\tau-\bar\eta),\varepsilon(\tau-\eta(\tau))\big)$. Hence the predicted states converge to the true states when the initial prediction error is small enough and the state stays in that rectangle.

## Expansion

The logarithmic change of variables makes the output equation linear in the unknown susceptible fraction, so a Luenberger-type gain $(\alpha_1,\alpha_2)$ suffices; quadratic stability follows by solving the Lyapunov equation for the frozen matrix with $SI$ and $I$ at the extremes of their admissible ranges and checking the cross terms, which gives the explicit gain inequalities. For the delayed problem, a chain of observers (or a time rescaling by $\beta$) turns measurement and input delays into a state delay in the error equation. Differentiating the Lyapunov–Krasovskii functional and applying Jensen's inequality bounds $\dot V$ by a quadratic form in $(\varepsilon,\dot\varepsilon,\varepsilon(\tau-\bar\eta),\varepsilon(\tau-\eta(\tau)))$; adding the descriptor identity through free matrices $P_2,P_3$ gives the LMI, and convexity reduces the polytope to its vertices.

## Sources

- Fernando Castaños, Sabine Mondié, "Observer‐based predictor for a susceptible‐infectious‐recovered model with delays: An optimal‐control case study", International Journal of Robust and Nonlinear Control 31 (2021), 5118–5133, <https://doi.org/10.1002/rnc.5522>. Published version of arXiv:2010.12106, cited next; locators there refer to the arXiv version.
- S. Mondié, F. Castaños, "Observer-based predictor for a SIR model with delays", arXiv:2010.12106 (2020), Section 2 (problem statement), Section 4 (delay-free observer and Proposition 1) and the predictor section (Lemma 1 and Theorem 1). <https://doi.org/10.48550/arXiv.2010.12106>
