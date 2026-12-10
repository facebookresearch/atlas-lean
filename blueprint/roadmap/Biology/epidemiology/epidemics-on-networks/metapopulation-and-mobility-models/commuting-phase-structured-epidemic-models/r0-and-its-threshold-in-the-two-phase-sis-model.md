# R0 and its threshold in the two-phase SIS model

This page concerns an SIS epidemic model of a community whose commuters alternate each day between a private phase in their residential district and a social phase at a central place. It gives the basic reproduction number of the model at its disease-free equilibrium and the condition under which this number is below one.

**Model.** A community of constant size $N$ has non-commuters, fraction $1 - p$, who always stay in the **private phase** (their residential district), and commuters, fraction $p \in (0,1)$, who alternate between the private phase and a **social phase** at a central place. Write $(\bar S, \bar I)$ for non-commuters, $(S, I)$ for commuters in the private phase and $(\tilde S, \tilde I)$ for commuters in the social phase. Commuters switch private $\to$ social at rate $m_{rc}$ and social $\to$ private at rate $m_{cr}$, separately for susceptibles ($m^S_{rc}$, $m^S_{cr}$) and infectives ($m^I_{rc}$, $m^I_{cr}$), with one-day cycles $1/m_{rc} + 1/m_{cr} = 1$. So $\tau_S = 1/m^S_{cr}$ and $\tau_I = 1/m^I_{cr}$, both in $(0,1)$, are the daily fractions of time in the social phase of susceptible and infective commuters. Infection forces are $\Lambda$ in the private phase (complete mixing of non-commuters and private-phase commuters) and $\tilde\Lambda$ in the social phase; recovery at rate $\rho < 1$ per day happens only in the private phase, and recovered individuals are susceptible again:

$$\begin{aligned}
\dot{\bar S} &= -\Lambda \bar S + \rho \bar I, & \dot{\bar I} &= \Lambda \bar S - \rho \bar I,\\
\dot S &= -\Lambda S + \rho I - m^S_{rc} S + m^S_{cr}\tilde S, & \dot I &= \Lambda S - \rho I - m^I_{rc} I + m^I_{cr}\tilde I,\\
\dot{\tilde S} &= -\tilde\Lambda \tilde S + m^S_{rc} S - m^S_{cr}\tilde S, & \dot{\tilde I} &= \tilde\Lambda \tilde S + m^I_{rc} I - m^I_{cr}\tilde I .
\end{aligned}$$

At the disease-free equilibrium $\bar S_0^* = (1-p)N$, $S_0^* = (1 - \tau_S)pN$, $\tilde S_0^* = \tau_S pN$. Let $\lambda_0^*$ and $\tilde\lambda_0^*$ be the derivatives of $\Lambda$ and $\tilde\Lambda$ with respect to infectives there.

**Theorem.** With

$$a = \frac{\lambda_0^*(\bar S_0^* + S_0^*)}{\rho},\qquad d = \frac{\rho + m^I_{rc}}{\rho}\cdot\frac{\tilde\lambda_0^*\tilde S_0^*}{m^I_{cr}},\qquad e = \frac{m^I_{rc}}{\rho}\cdot\frac{\lambda_0^* S_0^*}{\rho}\cdot\frac{\tilde\lambda_0^*\tilde S_0^*}{m^I_{cr}},$$

the basic reproduction number is

$$\mathcal{R}_0 = \tfrac12\Big(a + d + \sqrt{(a - d)^2 + 4e}\Big),$$

and $\mathcal{R}_0 < 1$ if and only if $a < 1$, $d < 1$ and $(1 - a)(1 - d) > e$.

## Expansion

The infected compartments are private-phase infectives (non-commuters and commuters, which mix completely and can be pooled at the threshold) and social-phase infectives, so the next-generation matrix is $2 \times 2$ and $\mathcal{R}_0$ is its Perron root; the threshold conditions are the usual ones for a nonnegative $2\times 2$ matrix to have spectral radius below one.

## Depends on

- [Basic reproduction number of the next-generation matrix](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Proof depends on

- [Basic reproduction number of the next-generation matrix](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Sources

- H. Seno, "An SIS model for the epidemic dynamics with two phases of the human day-to-day activity", Journal of Mathematical Biology (2020), Eq. (13) and Theorem 1, <https://doi.org/10.1007/s00285-020-01491-0>, PMCID PMC7139907.
