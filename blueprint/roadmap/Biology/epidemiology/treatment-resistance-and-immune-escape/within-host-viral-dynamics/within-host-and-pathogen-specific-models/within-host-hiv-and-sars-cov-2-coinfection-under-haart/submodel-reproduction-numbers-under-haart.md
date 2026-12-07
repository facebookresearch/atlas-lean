# Submodel reproduction numbers under HAART

This page concerns the two single-virus submodels of a within-host HIV–SARS-CoV-2 coinfection model under HAART, in which only one virus is present. It asks for the reproduction number of each submodel, computed by the next-generation matrix at its disease-free equilibrium, and for how therapy enters it.

**Setting.** In the coinfection model, healthy target cells $T$ are produced at the constant rate $\lambda$, all cells die at the rate $\mu$, HIV and SARS-CoV-2 infect target cells at the rates $k_1,k_2$, infected cells release virions with the burst sizes $n_H,n_S$, and free virions $V_H, V_S$ are cleared at the rates $\sigma_H,\sigma_S$. All parameters are positive. HAART enters through the efficacies $\epsilon_{RT}, \epsilon_P \in [0,1)$ of reverse-transcriptase and protease inhibitors. Cells infected by HIV only are $I_H$, cells infected by SARS-CoV-2 only are $I_S$, and coinfected cells are $C$. The HIV submodel is the model with no SARS-CoV-2 ($I_S = V_S = C = 0$):

$$\begin{aligned}
\dot T &= \lambda - k_1(1-\epsilon_{RT})TV_H - \mu T,\\
\dot I_H &= k_1(1-\epsilon_{RT})TV_H - \mu I_H,\\
\dot V_H &= n_H(1-\epsilon_P)\mu I_H - \sigma_H V_H,
\end{aligned}$$

and the SARS-CoV-2 submodel is the model with no HIV ($I_H = V_H = C = 0$):

$$\begin{aligned}
\dot T &= \lambda - k_2TV_S - \mu T,\\
\dot I_S &= k_2TV_S - \mu I_S,\\
\dot V_S &= n_S\mu I_S - \sigma_S V_S.
\end{aligned}$$

Each submodel has the disease-free equilibrium $(\lambda/\mu, 0, 0)$. Its reproduction number is the spectral radius of its next-generation matrix $FV^{-1}$ there, where $F$ collects the new-infection terms and $V$ the remaining terms of the infected compartments. The threshold of each virus is its reproduction number equal to $1$.

**Proposition.** The single-virus submodels have reproduction numbers
$$\mathcal R_{\mathrm{hiv}} = \frac{k_1 n_H(1-\epsilon_{RT})(1-\epsilon_P)\lambda}{\mu\,\sigma_H}, \qquad \mathcal R_{\mathrm{sars}} = \frac{k_2 n_S\lambda}{\mu\,\sigma_S}.$$
Therapy lowers $\mathcal R_{\mathrm{hiv}}$ by the factor $(1-\epsilon_{RT})(1-\epsilon_P)$ and so can clear HIV without affecting the SARS-CoV-2 threshold.

## Depends on

None.

## Proof depends on

- [Basic reproduction number of the next-generation matrix](../../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Proof sketch

For the HIV submodel, a virion infects $k_1(1-\epsilon_{RT})\lambda/\mu$ cells per unit time during its mean lifetime $1/\sigma_H$, and each infected cell releases $n_H(1-\epsilon_P)$ virions over its lifetime, giving $\mathcal R_{\mathrm{hiv}}$; the SARS-CoV-2 submodel is analogous.

## Sources

- João Paulo Simões Maurício de Carvalho, "Qualitative analysis of HAART effects on HIV and SARS-CoV-2 coinfection model", *Applications of Mathematics* 70 (2025), 495–516, <https://doi.org/10.21136/am.2025.0280-24>. Preprint version: arXiv:2411.01374 (2024), Section 3 (submodel analysis, reproduction numbers of the HIV and SARS-CoV-2 submodels) and Section 4 (sensitivity analysis), <https://doi.org/10.48550/arXiv.2411.01374>.
