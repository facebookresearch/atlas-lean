# Positivity and boundedness of the HIV–SARS-CoV-2 coinfection model

This page concerns a within-host model of HIV and SARS-CoV-2 coinfection of target cells under highly active antiretroviral therapy (HAART). It asks whether solutions that start with non-negative cell and virion counts keep them non-negative, and whether they stay bounded for all time.

**Model.** Healthy target cells $T$, cells infected by HIV only ($I_H$) or SARS-CoV-2 only ($I_S$), coinfected cells $C$, and free virions $V_H, V_S$ satisfy

$$\begin{aligned}
\dot T &= \lambda - k_1(1-\epsilon_{RT})TV_H - k_2TV_S - \mu T,\\
\dot I_H &= k_1(1-\epsilon_{RT})TV_H - k_2I_HV_S - \mu I_H,\\
\dot I_S &= k_2TV_S - k_1(1-\epsilon_{RT})I_SV_H - \mu I_S,\\
\dot V_H &= n_H(1-\epsilon_P)\mu I_H - \sigma_H V_H,\\
\dot V_S &= n_S\mu I_S - \sigma_S V_S,\\
\dot C &= k_1(1-\epsilon_{RT})I_SV_H + k_2I_HV_S - \mu C,
\end{aligned}$$

with all parameters positive. HAART enters through the efficacies $\epsilon_{RT}, \epsilon_P \in [0,1)$ of reverse-transcriptase and protease inhibitors; $k_1,k_2$ are infection rates, $n_H, n_S$ burst sizes, $\sigma_H,\sigma_S$ clearance rates and $\lambda/\mu$ the cell-free target-cell level. Here $\lambda$ is the constant production rate of target cells and $\mu$ the common death rate of all cells. $\mathbb R^6_{\ge0}$ is the set of states $(T, I_H, I_S, V_H, V_S, C)$ whose six entries are all non-negative.

**Theorem.** Solutions starting in $\mathbb R^6_{\ge0}$ stay non-negative and bounded.

## Depends on

None.

## Proof depends on

None.

## Proof sketch

Boundedness follows from adding the cell equations, $\frac{d}{dt}(T + I_H + I_S + C) = \lambda - \mu(T + I_H + I_S + C)$. The source bounds the virion total $V_H + V_S$ in the same way, and its proof of that bound takes $\sigma_H = \sigma_S$.

## Sources

- João Paulo Simões Maurício de Carvalho, "Qualitative analysis of HAART effects on HIV and SARS-CoV-2 coinfection model", *Applications of Mathematics* 70 (2025), 495–516, <https://doi.org/10.21136/am.2025.0280-24>. Preprint version: arXiv:2411.01374 (2024), Theorem 1 (Section 3), <https://doi.org/10.48550/arXiv.2411.01374>.
