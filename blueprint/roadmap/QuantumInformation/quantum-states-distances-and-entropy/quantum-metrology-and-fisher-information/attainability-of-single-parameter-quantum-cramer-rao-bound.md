# Attainability of the single-parameter quantum Cramér–Rao bound via SLD eigenbasis

For any smooth one-parameter family of finite-dimensional states $\rho_\theta$, measuring in the eigenbasis of the symmetric logarithmic derivative $L_\theta$ saturates $F_{\mathrm{cl}}(\{P_j\}; \rho_\theta) = F_Q(\rho_\theta)$ pointwise at $\theta$, and under $C^2$ full-rank regularity adaptive single-copy schemes asymptotically attain the bound.

Let $\rho_\theta$ ($\theta \in I \subseteq \mathbb{R}$) be a $C^1$ family of density operators on a positive finite-dimensional Hilbert space $\mathcal{H}$ with SLD $L_{\theta_0}$ at an interior point $\theta_0 \in I$. Since $L_{\theta_0}$ is Hermitian, it admits an orthonormal eigenbasis $\{|e_j\rangle\}_{j=1}^{d}$ with real eigenvalues $\ell_j \in \mathbb{R}$, $L_{\theta_0} = \sum_{j=1}^{d} \ell_j |e_j\rangle\langle e_j|$, defining the projective measurement $P_j = |e_j\rangle\langle e_j|$.

**(1) Exact pointwise saturation of Fisher information.** (Braunstein–Caves 1994) The classical Fisher information of $\{P_j\}_{j=1}^{d}$ at $\theta_0$ equals the quantum Fisher information:

$$
F_{\mathrm{cl}}\bigl(\{P_j\}_{j=1}^{d};\, \rho_{\theta_0}\bigr) = F_Q(\rho_{\theta_0}).
$$

**(2) Local unbiased saturation and adaptive asymptotic efficiency.** Whenever $F_Q(\rho_{\theta_0}) > 0$, the single-copy estimator $\hat{\theta}(j) = \theta_0 + \ell_j / F_Q(\rho_{\theta_0})$ is locally unbiased at $\theta_0$ with exact variance $\operatorname{Var}_{\theta_0}(\hat{\theta}) = 1 / F_Q(\rho_{\theta_0})$. Moreover, if $\theta \mapsto \rho_\theta$ is a $C^2$ identifiable full-rank model on an open interval $I$ with continuous SLD $L_\theta$ and $F_Q(\rho_\theta) > 0$ (Barndorff-Nielsen–Gill 2000; Fujiwara 2006), an adaptive two-stage or sequential single-copy measurement protocol (measuring a preliminary fraction of copies to localize $\tilde{\theta}$ and then measuring $L_{\tilde{\theta}}$ on the remaining copies) produces a strongly consistent, asymptotically normal estimator $\hat{\theta}_M$ satisfying $\sqrt{M}(\hat{\theta}_M - \theta_0) \xrightarrow{d} \mathcal{N}\bigl(0, 1/F_Q(\rho_{\theta_0})\bigr)$.

## Proof sketch

For each eigenprojector $P_j$ of $L_{\theta_0}$, $L_{\theta_0} P_j = \ell_j P_j$, so $\partial_\theta p_{\theta_0}(j) = \operatorname{Re}\operatorname{Tr}(P_j \rho_{\theta_0} L_{\theta_0}) = \ell_j p_{\theta_0}(j)$ (automatically $0$ whenever $p_{\theta_0}(j) = 0$). Whenever $p_{\theta_0}(j) > 0$, $(\partial_\theta p_{\theta_0}(j))^2 / p_{\theta_0}(j) = \ell_j^2 p_{\theta_0}(j) = \operatorname{Tr}(P_j \rho_{\theta_0} L_{\theta_0}^2)$. Summing over all $j$ with $p_{\theta_0}(j) > 0$ (terms with $p_{\theta_0}(j) = 0$ satisfy $P_j \rho_{\theta_0} = 0$ and contribute $0$ to $\operatorname{Tr}(\rho_{\theta_0} L_{\theta_0}^2)$) yields $F_{\mathrm{cl}}(\{P_j\}; \rho_{\theta_0}) = F_Q(\rho_{\theta_0})$. Direct evaluation verifies $\mathbb{E}[\hat{\theta}] = \theta_0$, $\partial_\theta \mathbb{E}[\hat{\theta}] = 1$, and $\operatorname{Var}(\hat{\theta}) = 1/F_Q(\rho_{\theta_0})$. Adaptive asymptotic normality follows from strong consistency of the preliminary estimator $\tilde{\theta}_M \to \theta_0$ and continuity of the Fisher information along the eigenbasis of $L_{\tilde{\theta}_M}$ (Fujiwara 2006).

## Depends on

- [Single-parameter quantum Cramér–Rao bound](single-parameter-quantum-cramer-rao-bound.md)

## Proof depends on

- [Single-parameter quantum Cramér–Rao bound](single-parameter-quantum-cramer-rao-bound.md)

## Sources

- S. L. Braunstein and C. M. Caves, *Statistical distance and the geometry of quantum states*, Phys. Rev. Lett. 72 (1994), 3439–3443, equations (12)–(14). <https://doi.org/10.1103/PhysRevLett.72.3439>
- O. E. Barndorff-Nielsen and R. D. Gill, *Fisher information in quantum statistics*, J. Phys. A: Math. Gen. 33 (2000), 4481–4490, Section 4. <https://doi.org/10.1088/0305-4470/33/24/306>
- A. Fujiwara, *Strong consistency and asymptotic efficiency for adaptive quantum estimation problems*, J. Phys. A: Math. Gen. 39 (2006), 12489–12504, Theorem 2. <https://doi.org/10.1088/0305-4470/39/40/014>
