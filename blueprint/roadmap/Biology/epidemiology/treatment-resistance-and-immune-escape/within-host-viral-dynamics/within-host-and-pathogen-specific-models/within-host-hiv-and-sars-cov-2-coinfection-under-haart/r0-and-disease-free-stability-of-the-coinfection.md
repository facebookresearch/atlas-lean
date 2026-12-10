# R0 and disease-free stability of the coinfection model

This page concerns a within-host model of HIV and SARS-CoV-2 coinfection of target cells under HAART. It asks for the basic reproduction number of the full six-dimensional model, in terms of the reproduction numbers of its single-virus submodels, and for the stability of the model's disease-free equilibrium.

**Model.** Healthy target cells $T$, cells infected by HIV only ($I_H$) or SARS-CoV-2 only ($I_S$), coinfected cells $C$, and free virions $V_H, V_S$ satisfy

$$\begin{aligned}
\dot T &= \lambda - k_1(1-\epsilon_{RT})TV_H - k_2TV_S - \mu T,\\
\dot I_H &= k_1(1-\epsilon_{RT})TV_H - k_2I_HV_S - \mu I_H,\\
\dot I_S &= k_2TV_S - k_1(1-\epsilon_{RT})I_SV_H - \mu I_S,\\
\dot V_H &= n_H(1-\epsilon_P)\mu I_H - \sigma_H V_H,\\
\dot V_S &= n_S\mu I_S - \sigma_S V_S,\\
\dot C &= k_1(1-\epsilon_{RT})I_SV_H + k_2I_HV_S - \mu C,
\end{aligned}$$

with all parameters positive. HAART enters through the efficacies $\epsilon_{RT}, \epsilon_P \in [0,1)$ of reverse-transcriptase and protease inhibitors; $k_1,k_2$ are infection rates, $n_H, n_S$ burst sizes, $\sigma_H,\sigma_S$ clearance rates and $\lambda/\mu$ the cell-free target-cell level, where $\lambda$ is the constant production rate of target cells and $\mu$ the common death rate of all cells. The single-virus submodels, with only HIV or only SARS-CoV-2 present, have the reproduction numbers

$$\mathcal R_{\mathrm{hiv}} = \frac{k_1 n_H(1-\epsilon_{RT})(1-\epsilon_P)\lambda}{\mu\,\sigma_H}, \qquad \mathcal R_{\mathrm{sars}} = \frac{k_2 n_S\lambda}{\mu\,\sigma_S}.$$

$\mathcal R_0$ is the basic reproduction number of the full model: the spectral radius of its next-generation matrix $FV^{-1}$ at the disease-free equilibrium $(\lambda/\mu, 0,0,0,0,0)$.

**Theorem.** The full model has
$$\mathcal R_0 = \max\{\mathcal R_{\mathrm{hiv}}, \mathcal R_{\mathrm{sars}}\}.$$
The disease-free equilibrium $(\lambda/\mu, 0,0,0,0,0)$ is locally asymptotically stable if $\mathcal R_0 < 1$ and unstable if $\mathcal R_0 > 1$.

## Depends on

- [Submodel reproduction numbers under HAART](submodel-reproduction-numbers-under-haart.md)

## Proof depends on

- [Basic reproduction number of the next-generation matrix](../../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)
- [Submodel reproduction numbers under HAART](submodel-reproduction-numbers-under-haart.md)

## Proof sketch

At the disease-free equilibrium the infected compartments $(I_H, I_S, V_H, V_S, C)$ decouple into an HIV block and a SARS-CoV-2 block, because the coinfection terms $k_2I_HV_S$ and $k_1(1-\epsilon_{RT})I_SV_H$ are quadratic in infected variables and vanish from the linearization. The next-generation matrix $FV^{-1}$ is therefore block-diagonal, and its spectral radius is the larger of the two block radii, $\mathcal R_{\mathrm{hiv}}$ and $\mathcal R_{\mathrm{sars}}$.

## Sources

- João Paulo Simões Maurício de Carvalho, "Qualitative analysis of HAART effects on HIV and SARS-CoV-2 coinfection model", *Applications of Mathematics* 70 (2025), 495–516, <https://doi.org/10.21136/am.2025.0280-24>. Preprint version: arXiv:2411.01374 (2024), Theorem 3 (Section 3), proved in Section 6, <https://doi.org/10.48550/arXiv.2411.01374>.
