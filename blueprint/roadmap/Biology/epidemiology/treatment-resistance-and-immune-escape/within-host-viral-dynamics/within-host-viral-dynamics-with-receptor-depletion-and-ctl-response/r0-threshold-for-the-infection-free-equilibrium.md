# R0 threshold for the infection-free equilibrium

This page concerns a within-host model of SARS-CoV-2 infection in which viral entry needs the ACE2 receptor and a CTL response kills infected cells. It asks when the infection-free state of the model is stable, in terms of the within-host reproduction number $R_0$.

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

**Proposition.** The infection-free equilibrium $(T_0, 0, 0, E_0, 0)$ is locally asymptotically stable if $R_0 < 1$ and unstable if $R_0 > 1$.

## Depends on

- [Basic reproduction number of the next-generation matrix](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Proof depends on

- [Basic reproduction number of the next-generation matrix](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)
- [$R_0$ as a threshold for the linearized infected subsystem](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/is-hurwitz-sub-iff-r0-lt-one.md)
- [Unstable mode of the infected subsystem exactly when $R_0 > 1$](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/exists-re-pos-iff-one-lt-r0.md)

## Expansion

At the infection-free state the infected subsystem is $I' = \beta E_0 T_0 V - d_I I$, $V' = m d_I I - d_V V$ (the CTL equation decouples with eigenvalue $-d_c$, and $T$, $E$ relax at rates $d_T$, $d_E$). Its next-generation matrix has spectral radius $\beta E_0 T_0 \cdot m d_I/(d_I d_V) = R_0$, which gives the proposition.

## Sources

- A. N. Chatterjee, F. Al Basir, "A model for SARS-CoV-2 infection with treatment", *Computational and Mathematical Methods in Medicine* 2020 (2020) 1352982, Section 3.2, Theorem 1 ($R_0$ in Eq. (14)). <https://doi.org/10.1155/2020/1352982> (PMC7463400).
