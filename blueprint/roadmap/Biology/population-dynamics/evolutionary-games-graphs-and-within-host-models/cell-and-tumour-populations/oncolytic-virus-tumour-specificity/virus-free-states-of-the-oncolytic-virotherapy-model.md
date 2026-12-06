# Virus-free states of the oncolytic virotherapy model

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

**Virus-free states.** With $N_I = T_I = V = Y_V = 0$, the model's steady states with $N_S, T_S, Y_T \ge 0$, other than the zero state, are

- $E_N$: $N_S = K_N$, $T_S = Y_T = 0$;
- $E_T$: $N_S = 0$, $T_S = T_S^0$, $Y_T = Y_T^0$;
- $E_{NT}$: $N_S = K_N$, $T_S = T_S^0$, $Y_T = Y_T^0$,

where

$$
T_S^0 = \frac{-b + \sqrt{b^2 - 4ac}}{2a}, \qquad a = r_T \xi, \quad \xi = h \delta_T + p_T, \quad b = (\gamma_T - r_T) K_T \xi + (h r_T - K_T \gamma_T) h \delta_T, \quad c = -K_T \delta_T h^2 r_T,
$$

and $Y_T^0 = p_T T_S^0 / (\delta_T (T_S^0 + h))$.

## Sources

- K. J. Mahasa, A. Eladdadi, L. de Pillis, R. Ouifki, "Oncolytic potency and reduced virus tumor-specificity in oncolytic virotherapy. A mathematical modelling approach", PLoS ONE 12 (2017) e0184347, model Equations (1)–(7) and virus-free steady states (8)–(10), <https://doi.org/10.1371/journal.pone.0184347> (PMC5608221).
