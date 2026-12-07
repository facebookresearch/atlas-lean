# L1 cost of the NSN feedback in the SIR model

This page concerns the total $L^1$ cost of the null–singular–null (NSN) feedback in the SIR model with an intervention that scales down transmission. The cost is taken as a function of the prevalence level that the feedback holds. The page answers how much intervention, integrated over time, the feedback spends.

**Setting.** In the SIR model with an intervention $u(t)\in[0,1]$ that scales down transmission,

$$\dot S=-\beta SI(1-u),\qquad \dot I=\beta SI(1-u)-\gamma I ,$$

$S$ and $I$ are the proportions of susceptible and infected individuals, and $\beta$ and $\gamma$ are the transmission and recovery rates. Assume $\mathcal R_0=\beta/\gamma>1$. Let $S_h=\gamma/\beta$ be the herd-immunity threshold, and take an initial state $(S_0,I_0)$ with $S_0>0$, $I_0>0$, $S_0+I_0\le1$ and $S_0>S_h$. Without intervention the peak is $I_h=I_0+S_0-S_h-S_h\log(S_0/S_h)$, attained when $S=S_h$.

**NSN feedback.** For a target $\bar I\in[I_0,I_h]$, the "null–singular–null" feedback is

$$\psi_{\bar I}(S,I)=\begin{cases}1-\dfrac{S_h}{S},& I=\bar I\ \text{and}\ S>S_h,\\[1mm] 0,&\text{otherwise}:\end{cases}$$

It does nothing until $I$ reaches $\bar I$. Then it holds $I\equiv\bar I$ until $S$ drops to $S_h$; this is a singular arc on which the effective reproduction number is exactly one. Then it stops. Let $u(t)=\psi_{\bar I}(S(t),I(t))$ be the control that this feedback generates, and let $\mathcal L(\bar I)$ be its total cost $\int_0^\infty u\,dt$.

**Theorem.** For every target $\bar I\in[I_0,I_h]$, the total cost of the NSN feedback is

$$\mathcal L(\bar I)=\int_0^\infty u\,dt=\frac{I_h-\bar I}{\beta S_h\bar I}.$$

## Expansion

On the arc $I\equiv\bar I$ one needs $\beta S(1-u)=\gamma$, that is $u=1-S_h/S$, and $\dot S=-\gamma\bar I$. So $S$ decreases linearly from $\bar S$, the value of $S$ when $I$ reaches $\bar I$, to $S_h$. Integrating $u\,dt=(1-S_h/S)\,dS/(-\gamma\bar I)$ and using the first integral $S+I-S_h\log S=\text{const}$ of the uncontrolled phase gives $\mathcal L(\bar I)$ in closed form.

## Sources

- Emilio Molina, Alain Rapaport, "An optimal feedback control that minimizes the epidemic peak in the SIR model under a budget constraint", Automatica 146 (2022), 110596, <https://doi.org/10.1016/j.automatica.2022.110596>. Published version of arXiv:2203.05800, cited next; locators there refer to the arXiv version.
- E. Molina, A. Rapaport, "An optimal feedback control that minimizes the epidemic peak in the SIR model under a budget constraint", arXiv:2203.05800 (2022), Proposition 1. <https://doi.org/10.48550/arXiv.2203.05800>
