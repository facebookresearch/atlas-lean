# Peak and control bound of the NSN feedback

This page concerns the null–singular–null (NSN) feedback in the SIR model with an intervention that scales down transmission. It answers three questions: what epidemic peak the feedback produces, how large the control it generates can get, and how that control ends.

**Setting.** In the SIR model with an intervention $u(t)\in[0,1]$ that scales down transmission,

$$\dot S=-\beta SI(1-u),\qquad \dot I=\beta SI(1-u)-\gamma I ,$$

$S$ and $I$ are the proportions of susceptible and infected individuals, and $\beta$ and $\gamma$ are the transmission and recovery rates. Assume $\mathcal R_0=\beta/\gamma>1$. Let $S_h=\gamma/\beta$ be the herd-immunity threshold, and take an initial state $(S_0,I_0)$ with $S_0>0$, $I_0>0$, $S_0+I_0\le1$ and $S_0>S_h$. Without intervention the peak is $I_h=I_0+S_0-S_h-S_h\log(S_0/S_h)$, attained when $S=S_h$. Write $\max_tI(t)$ for $\max_{t\ge0}I(t)$, the largest value of $I(t)$ over all times $t\ge0$ (the epidemic peak).

**NSN feedback.** For a target $\bar I\in[I_0,I_h]$, the "null–singular–null" feedback is

$$\psi_{\bar I}(S,I)=\begin{cases}1-\dfrac{S_h}{S},& I=\bar I\ \text{and}\ S>S_h,\\[1mm] 0,&\text{otherwise}:\end{cases}$$

It does nothing until $I$ reaches $\bar I$. Then it holds $I\equiv\bar I$ until $S$ drops to $S_h$; this is a singular arc on which the effective reproduction number is exactly one. Then it stops. The control is the function $u(t)=\psi_{\bar I}(S(t),I(t))$ that this feedback generates.

**Lemma.** Under the NSN feedback $\max_tI(t)=\bar I$, the control never exceeds $u_{\max}(\bar I)=1-S_h/\bar S<1$, where $\bar S$ solves $\bar S-S_h\log\bar S=S_0+I_0-S_h\log S_0-\bar I$, and the control switches off continuously at the end of the singular arc.

## Expansion

On the arc $I\equiv\bar I$ one needs $\beta S(1-u)=\gamma$, that is $u=1-S_h/S$, and $\dot S=-\gamma\bar I$. So $S$ decreases linearly from $\bar S$ to $S_h$. Here $\bar S$ is the value of $S$ when $I$ reaches $\bar I$, and it follows from the first integral $S+I-S_h\log S=\text{const}$ of the uncontrolled phase.

## Sources

- Emilio Molina, Alain Rapaport, "An optimal feedback control that minimizes the epidemic peak in the SIR model under a budget constraint", Automatica 146 (2022), 110596, <https://doi.org/10.1016/j.automatica.2022.110596>. Published version of arXiv:2203.05800, cited next; locators there refer to the arXiv version.
- E. Molina, A. Rapaport, "An optimal feedback control that minimizes the epidemic peak in the SIR model under a budget constraint", arXiv:2203.05800 (2022), Lemma 1 and Remark 2. <https://doi.org/10.48550/arXiv.2203.05800>
