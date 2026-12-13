# Control reproduction number of a home-quarantine model with asymptomatic and diagnosed classes

**Model.** In a population divided into susceptible $S$, home-quarantined $Q$, exposed $E$ (not infectious), asymptomatic infectious $A$, symptomatic infectious $I$, diagnosed (isolated) $D$ and recovered $R$ individuals,

$$
\begin{aligned}
\dot S &= -\beta S (I + \theta A) - pS + \lambda Q, & \dot Q &= pS - \lambda Q,\\
\dot E &= \beta S (I + \theta A) - \sigma E, & \dot A &= \sigma(1 - \rho) E - (\epsilon_A + \gamma_A) A,\\
\dot I &= \sigma\rho E - (\gamma_I + d_I + \epsilon_I) I, & \dot D &= \epsilon_A A + \epsilon_I I - (d_D + \gamma_D) D,\\
\dot R &= \gamma_A A + \gamma_I I + \gamma_D D ,
\end{aligned}
$$

where $\beta > 0$ is the contact rate, $\theta \in (0,1)$ the relative infectiousness of asymptomatic cases, $p$ and $\lambda$ the quarantine and release rates, $\sigma$ the rate of leaving latency, $\rho \in (0,1)$ the symptomatic fraction, $\epsilon_A, \epsilon_I$ the diagnosis rates, $\gamma_A, \gamma_I, \gamma_D$ recovery rates and $d_I, d_D$ disease death rates, all rates and coefficients being positive constants. Diagnosed individuals are isolated and do not transmit.

**Proposition (control reproduction number).** At the infection-free state with susceptible level $S_0 > 0$, the next-generation matrices on the infected compartments $(E, A, I)$ are

$$
\mathcal{F} = \begin{pmatrix} 0 & \beta\theta S_0 & \beta S_0 \\ 0 & 0 & 0 \\ 0 & 0 & 0 \end{pmatrix}, \qquad \mathcal{V} = \begin{pmatrix} \sigma & 0 & 0 \\ -\sigma(1 - \rho) & \epsilon_A + \gamma_A & 0 \\ -\sigma\rho & 0 & \gamma_I + d_I + \epsilon_I \end{pmatrix},
$$

and the control reproduction number, with $r$ the spectral radius, is

$$
\mathcal{R}_c^0 = r(\mathcal{F}\mathcal{V}^{-1}) = \Big(\frac{\beta\theta(1 - \rho)}{\epsilon_A + \gamma_A} + \frac{\beta\rho}{\gamma_I + d_I + \epsilon_I}\Big) S_0 .
$$

Replacing $S_0$ by $S(t)$ gives the effective control reproduction number $\mathcal{R}_c(t)$.

## Remarks

The source assumes that "(1) All coefficients involved in the model are positive constants" (Section 2.1), which makes every rate and coefficient of the model positive and gives $0 < \rho < 1$; it leaves implicit that the initial susceptible population $S_0$, at which it evaluates its control reproduction number (Equation (2.2)), is positive.

## Expansion

Derived here, not stated in the source: since $\mathcal{F}$ has a single nonzero row, $\mathcal{F}\mathcal{V}^{-1}$ has rank one (for $S_0>0$) and its spectral radius is the $(1,1)$ entry: the expected number of new exposed individuals produced by one exposed individual. That individual becomes asymptomatic with probability $1 - \rho$ and then infects at rate $\beta\theta S_0$ for a mean time $1/(\epsilon_A + \gamma_A)$, or becomes symptomatic with probability $\rho$ and infects at rate $\beta S_0$ for a mean time $1/(\gamma_I + d_I + \epsilon_I)$. The quarantine flow $S \leftrightarrow Q$ enters only through the available susceptible level: at the quarantine equilibrium $S_0 = \lambda N/(p + \lambda)$ for a closed population of size $N$ without disease, so stronger quarantine (larger $p$, smaller $\lambda$) lowers $\mathcal{R}_c^0$ proportionally.

Derived here, not stated in the source: $\mathcal{R}_c(t)$ is proportional to $S(t)$, so it decreases as home quarantine moves susceptibles into $Q$, and it decreases as faster diagnosis shortens the infectious periods $1/(\epsilon_A + \gamma_A)$ and $1/(\gamma_I + d_I + \epsilon_I)$: for $S(t) > 0$, $\partial \mathcal{R}_c/\partial \epsilon_A = -\beta\theta(1 - \rho) S(t)/(\epsilon_A + \gamma_A)^2 < 0$ and $\partial \mathcal{R}_c/\partial \epsilon_I = -\beta\rho S(t)/(\gamma_I + d_I + \epsilon_I)^2 < 0$.

Statement prerequisites:

- [Basic reproduction number of the next-generation matrix](../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Sources

- Jiwei Jia, Jian Ding, Siyu Liu, Guidong Liao, Jingzhi Li, Ben Duan, Guoqing Wang and Ran Zhang, "Modeling the control of COVID-19: impact of policy interventions and meteorological factors", Electronic Journal of Differential Equations 2020 (2020), No. 23, 1–24, Section 2.1: assumption (1) (p. 4), the model (2.1) and the control reproduction number (2.2) (p. 5), the matrices $F$ and $V$ and the effective control reproduction number (2.3) (p. 6), <https://doi.org/10.58997/ejde.2020.23>. Its Section 2.1 is Section 2.1 of the arXiv version, arXiv:2003.02985, with the same assumption and equations.
- P. van den Driessche and J. Watmough, "Reproduction numbers and sub-threshold endemic equilibria for compartmental models of disease transmission", Mathematical Biosciences 180 (2002), 29–48, <https://doi.org/10.1016/S0025-5564(02)00108-6>.
