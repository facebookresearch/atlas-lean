# Virus reproduction number split between tumour and normal cells

**Model.** Let $N_S, N_I$ be uninfected and infected normal cells, $T_S, T_I$ uninfected and infected tumour cells, $V$ free virus, $Y_T$ tumour-specific and $Y_V$ virus-specific immune cells, with a delay $\tau \ge 0$ in the antiviral response and all parameters positive:

$$\begin{aligned}
N_S' &= r_N N_S \Bigl(1 - \tfrac{N_S + N_I}{K_N}\Bigr) - \beta_N N_S V, \qquad
T_S' = r_T T_S \Bigl(1 - \tfrac{T_S + T_I}{K_T}\Bigr) - \beta_T T_S V - \gamma_T \tfrac{Y_T}{h + Y_T} T_S,\\
N_I' &= \beta_N N_S V - \lambda_N N_I - \gamma_V Y_V N_I, \qquad
T_I' = \beta_T T_S V - \lambda_T T_I - \gamma_T \tfrac{Y_T}{h + Y_T} T_I - \gamma_V Y_V T_I,\\
V' &= b_T \lambda_T T_I + b_N \lambda_N N_I - \omega V,\\
Y_T' &= p_T \frac{T_S + T_I}{h + T_S + T_I} - \delta_T Y_T, \qquad
Y_V' = p_V \bigl(T_I(t - \tau) + N_I(t - \tau)\bigr) - \delta_V Y_V .
\end{aligned}$$

**Reproduction number.** At a virus-free state ($N_I = T_I = V = Y_V = 0$) with uninfected normal cells $N_S \ge 0$, uninfected tumour cells $T_S \ge 0$ and tumour immunity $Y_T \ge 0$, the Jacobians on the infected compartments $(N_I, T_I, V)$ of the new infections and of the other transfers of Eqs. (3)–(5) are

$$
F = \begin{pmatrix} 0 & 0 & \beta_N N_S \\ 0 & 0 & \beta_T T_S \\ 0 & 0 & 0 \end{pmatrix}, \qquad
V = \begin{pmatrix} \lambda_N & 0 & 0 \\ 0 & \lambda_T + \gamma_T \tfrac{Y_T}{h + Y_T} & 0 \\ -b_N \lambda_N & -b_T \lambda_T & \omega \end{pmatrix}.
$$

The basic reproduction number $\mathcal{R}_0 = \rho(F V^{-1})$ is

$$\mathcal{R}_0 = \mathcal{R}_0^N + \mathcal{R}_0^T, \qquad
\mathcal{R}_0^N = \frac{b_N \beta_N N_S}{\omega}, \qquad
\mathcal{R}_0^T = \frac{b_T \beta_T T_S}{\omega} \cdot \frac{\lambda_T (Y_T + h)}{\lambda_T (Y_T + h) + \gamma_T Y_T},$$

the expected offspring of one virion through normal and through tumour cells. When $N_S > 0$, $\mathcal{R}_0^N > 0$ and the ratio $\mathcal{R}_0^T / \mathcal{R}_0^N$, which measures tumour specificity, is

$$
\frac{\mathcal{R}_0^T}{\mathcal{R}_0^N} = \frac{b_T \beta_T T_S}{b_N \beta_N N_S} \cdot \frac{\lambda_T (Y_T + h)}{\lambda_T (Y_T + h) + \gamma_T Y_T}.
$$

## Expansion

Follow one virion: it persists for mean time $1/\omega$, infecting normal cells at rate $\beta_N N_S$ and tumour cells at rate $\beta_T T_S$. An infected normal cell is removed only by lysis when $Y_V = 0$, so it releases $b_N$ virions; an infected tumour cell lyses before immune killing with probability $\lambda_T / (\lambda_T + \gamma_T Y_T/(h + Y_T))$ and then releases $b_T$ virions. Every infection cycle passes through $V$, so the virion-to-virion reproduction number is the sum of the two routes, and the virus invades the virus-free state iff $\mathcal{R}_0 > 1$. The delayed antiviral response vanishes at the virus-free state and so does not enter $\mathcal{R}_0$, although it shapes the post-invasion dynamics (oscillations, clearance). Allowing some infection of normal cells raises $\mathcal{R}_0$ through $\mathcal{R}_0^N$ and can sustain viral replication near the tumour, at the cost of lower specificity.

## Sources

- K. J. Mahasa, A. Eladdadi, L. de Pillis, R. Ouifki, "Oncolytic potency and reduced virus tumor-specificity in oncolytic virotherapy. A mathematical modelling approach", PLoS ONE 12 (2017) e0184347, model Equations (1)–(7), basic reproductive number (11) and S1 Text, Proposition 1, <https://doi.org/10.1371/journal.pone.0184347> (PMC5608221).
- P. van den Driessche and J. Watmough, "Reproduction numbers and sub-threshold endemic equilibria for compartmental models of disease transmission", Mathematical Biosciences 180 (2002), 29–48, the next-generation method.
