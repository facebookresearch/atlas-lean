# CTL invasion at the CTL-free equilibrium

This page concerns a within-host model of SARS-CoV-2 infection in which viral entry needs the ACE2 receptor and a CTL response kills infected cells. It asks when a small CTL response, introduced at the infected equilibrium without CTLs, can grow.

**Model.** Uninfected epithelial cells $T$, infected cells $I$, free virus $V$, surface receptor (ACE2) concentration $E$ and virus-specific CTLs $C$ satisfy

$$\begin{aligned}
T' &= \lambda_1 - \beta E V T - d_T T, &
I' &= \beta E V T - d_I I - p I C, &
V' &= m d_I I - d_V V, \\
E' &= \lambda_2 - \theta\beta E V T - d_E E, &
C' &= \alpha I C \Big(1 - \frac{C}{C_{\max}}\Big) - d_c C, & &
\end{aligned}$$

with positive parameters. Uninfected cells are produced at rate $\lambda_1$ and die at rate $d_T$. Receptor is produced at rate $\lambda_2$ and hydrolyzed at rate $d_E$. Infected cells die at rate $d_I$, and virions are removed at rate $d_V$. Infection needs a receptor, so the incidence is $\beta E V T$ with transmission rate $\beta$. Each entry destroys receptor at relative rate $\theta$. An infected cell releases on average $m$ virions. CTLs kill infected cells at rate $p$, proliferate logistically at rate $\alpha$ up to $C_{\max}$ in response to antigen, and decay at rate $d_c$.

Let $R_0 = m \beta \lambda_1 \lambda_2/(d_T d_E d_V)$, suppose $R_0 > 1$, and let $(\bar T, \bar I, \bar V, \bar E, 0)$ be the CTL-free infected equilibrium, with

$$\bar E = \frac{(\lambda_2 - \theta\lambda_1) + \sqrt{(\lambda_2 - \theta\lambda_1)^2 + 4 d_E \theta d_T d_V/(\beta m)}}{2 d_E},$$

$\bar T = d_V/(\beta m \bar E)$ and $\bar I = (\lambda_1 - d_T \bar T)/d_I$. The CTL direction is the $C$ coordinate. At an equilibrium with $C = 0$, the row of the Jacobian of the model for $C'$ is zero off its diagonal, so its diagonal entry is an eigenvalue of the linearization, the eigenvalue of the CTL direction. A CTL response can invade when a small CTL population introduced at the equilibrium grows.

**Proposition.** At this equilibrium the CTL direction has eigenvalue $\alpha \bar I - d_c$, so a CTL response can invade exactly when $\bar I > d_c/\alpha$.

## Depends on

- [Existence of the CTL-free infected equilibrium](existence-of-the-ctl-free-infected-equilibrium.md)

## Proof depends on

None.

## Expansion

The eigenvalue is the $(5,5)$ entry $\alpha I(1 - 2C/C_{\max}) - d_c$ of the Jacobian at $C = 0$.

## Sources

- A. N. Chatterjee, F. Al Basir, "A model for SARS-CoV-2 infection with treatment", *Computational and Mathematical Methods in Medicine* 2020 (2020) 1352982, Section 3.2, Eq. (11), entry $a_{55}$. The CTL invasion eigenvalue is derived here. <https://doi.org/10.1155/2020/1352982> (PMC7463400).
