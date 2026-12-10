# Existence of the CTL-free infected equilibrium

This page concerns a within-host model of SARS-CoV-2 infection in which viral entry needs the ACE2 receptor and a CTL response kills infected cells. It asks when the model has an infected equilibrium without CTLs, and gives that equilibrium in closed form.

**Model.** Uninfected epithelial cells $T$, infected cells $I$, free virus $V$, surface receptor (ACE2) concentration $E$ and virus-specific CTLs $C$ satisfy

$$\begin{aligned}
T' &= \lambda_1 - \beta E V T - d_T T, &
I' &= \beta E V T - d_I I - p I C, &
V' &= m d_I I - d_V V, \\
E' &= \lambda_2 - \theta\beta E V T - d_E E, &
C' &= \alpha I C \Big(1 - \frac{C}{C_{\max}}\Big) - d_c C, & &
\end{aligned}$$

with positive parameters. Uninfected cells are produced at rate $\lambda_1$ and die at rate $d_T$. Receptor is produced at rate $\lambda_2$ and hydrolyzed at rate $d_E$. Infected cells die at rate $d_I$, and virions are removed at rate $d_V$. Infection needs a receptor, so the incidence is $\beta E V T$ with transmission rate $\beta$. Each entry destroys receptor at relative rate $\theta$. An infected cell releases on average $m$ virions. CTLs kill infected cells at rate $p$, proliferate logistically at rate $\alpha$ up to $C_{\max}$ in response to antigen, and decay at rate $d_c$.

Let $T_0 = \lambda_1/d_T$, $E_0 = \lambda_2/d_E$ and

$$R_0 = \frac{m \beta \lambda_1 \lambda_2}{d_T d_E d_V} = \frac{m\beta T_0 E_0}{d_V}.$$

A CTL-free infected equilibrium is an equilibrium $(\bar T, \bar I, \bar V, \bar E, 0)$ of the model whose CTL component is $C = 0$. Here "with all components positive" means that its four components $\bar T$, $\bar I$, $\bar V$ and $\bar E$ are positive; its CTL component stays zero.

**Proposition.** A CTL-free infected equilibrium $(\bar T, \bar I, \bar V, \bar E, 0)$ with all components positive exists if and only if $R_0 > 1$. Its receptor level is the positive root
$$\bar E = \frac{(\lambda_2 - \theta\lambda_1) + \sqrt{(\lambda_2 - \theta\lambda_1)^2 + 4 d_E \theta d_T d_V/(\beta m)}}{2 d_E},$$
and $\bar T = d_V/(\beta m \bar E)$, $\bar I = (\lambda_1 - d_T \bar T)/d_I$, $\bar V = m d_I \bar I / d_V$.

## Depends on

None.

## Proof depends on

None.

## Expansion

The $I$ and $V$ equations at equilibrium give $\beta \bar E \bar V \bar T = d_I \bar I$ and $\bar T = d_V/(\beta m \bar E)$. The receptor equation becomes $\lambda_2 - \theta(\lambda_1 - d_T \bar T) - d_E \bar E = 0$, i.e. $q(\bar E) = d_E \bar E^2 - (\lambda_2 - \theta\lambda_1)\bar E - \theta d_T d_V/(\beta m) = 0$. Positivity of $\bar I$ requires $\bar E > E_c = d_T d_V/(\beta m \lambda_1)$, and since $q(E_c) = E_c (d_E E_c - \lambda_2)$, this holds iff $E_c < E_0$, iff $R_0 > 1$.

## Sources

- A. N. Chatterjee, F. Al Basir, "A model for SARS-CoV-2 infection with treatment", *Computational and Mathematical Methods in Medicine* 2020 (2020) 1352982, Section 3.1, equilibrium $E_2$ and Eq. (4). The closed form for $\bar E$ and the equivalence with $R_0 > 1$ are derived here; the source's printed expression for $\bar E$ contains sign errors. <https://doi.org/10.1155/2020/1352982> (PMC7463400).
