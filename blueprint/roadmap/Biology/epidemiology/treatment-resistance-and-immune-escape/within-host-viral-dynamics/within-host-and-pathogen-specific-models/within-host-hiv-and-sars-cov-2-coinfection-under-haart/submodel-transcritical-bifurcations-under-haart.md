# Submodel transcritical bifurcations under HAART

This page concerns the two single-virus submodels of a within-host HIV–SARS-CoV-2 coinfection model under HAART. It asks how the stability of each submodel's disease-free equilibrium, and the position and stability of its endemic equilibrium, change as the submodel's reproduction number passes through 1.

**Setting.** Target cells $T$ are produced at the constant rate $\lambda$ and all cells die at the rate $\mu$. HIV and SARS-CoV-2 infect target cells at the rates $k_1,k_2$, infected cells release virions with the burst sizes $n_H,n_S$, and free virions $V_H, V_S$ are cleared at the rates $\sigma_H,\sigma_S$. All parameters are positive. HAART enters through the efficacies $\epsilon_{RT}, \epsilon_P \in [0,1)$ of reverse-transcriptase and protease inhibitors. The HIV submodel, with HIV-infected cells $I_H$, and the SARS-CoV-2 submodel, with SARS-CoV-2-infected cells $I_S$, are

$$\begin{aligned}
\dot T &= \lambda - k_1(1-\epsilon_{RT})TV_H - \mu T, & \dot T &= \lambda - k_2TV_S - \mu T,\\
\dot I_H &= k_1(1-\epsilon_{RT})TV_H - \mu I_H, & \dot I_S &= k_2TV_S - \mu I_S,\\
\dot V_H &= n_H(1-\epsilon_P)\mu I_H - \sigma_H V_H, & \dot V_S &= n_S\mu I_S - \sigma_S V_S.
\end{aligned}$$

Each has the disease-free equilibrium $(\lambda/\mu, 0, 0)$. The reproduction number of the HIV submodel is $\mathcal R_{\mathrm{hiv}} = k_1 n_H(1-\epsilon_{RT})(1-\epsilon_P)\lambda/(\mu\,\sigma_H)$, and that of the SARS-CoV-2 submodel is $\mathcal R_{\mathrm{sars}} = k_2 n_S\lambda/(\mu\,\sigma_S)$. The endemic equilibria, in the coordinates $(T, I_H, V_H)$ and $(T, I_S, V_S)$, are

$$E^e_{\mathrm{hiv}} = \left(\frac{\sigma_H}{n_H k_1(1-\epsilon_{RT})(1-\epsilon_P)},\ \frac{n_H k_1\lambda(1-\epsilon_{RT})(1-\epsilon_P) - \mu\sigma_H}{n_H\mu k_1(1-\epsilon_{RT})(1-\epsilon_P)},\ \frac{n_H k_1\lambda(1-\epsilon_{RT})(1-\epsilon_P) - \mu\sigma_H}{k_1\sigma_H(1-\epsilon_{RT})}\right),$$

$$E^e_{\mathrm{sars}} = \left(\frac{\sigma_S}{n_S k_2},\ \frac{n_S k_2\lambda - \mu\sigma_S}{n_S\mu k_2},\ \frac{n_S k_2\lambda - \mu\sigma_S}{k_2\sigma_S}\right).$$

The positive orthant is the set of points whose three coordinates are all positive.

**Theorem.** In each submodel the disease-free equilibrium is stable for reproduction number below $1$; the endemic equilibrium $E^e_{\mathrm{hiv}}$ (respectively $E^e_{\mathrm{sars}}$) enters the positive orthant through a transcritical bifurcation at $\mathcal R_{\mathrm{hiv}} = 1$ (respectively $\mathcal R_{\mathrm{sars}} = 1$) and is locally asymptotically stable above it.

## Depends on

- [Submodel reproduction numbers under HAART](submodel-reproduction-numbers-under-haart.md)

## Proof depends on

- [Submodel reproduction numbers under HAART](submodel-reproduction-numbers-under-haart.md)

## Sources

- João Paulo Simões Maurício de Carvalho, "Qualitative analysis of HAART effects on HIV and SARS-CoV-2 coinfection model", *Applications of Mathematics* 70 (2025), 495–516, <https://doi.org/10.21136/am.2025.0280-24>. Preprint version: arXiv:2411.01374 (2024), Theorem 2 (Section 3), proved in Section 5 with Lemmas 1–4, <https://doi.org/10.48550/arXiv.2411.01374>.
