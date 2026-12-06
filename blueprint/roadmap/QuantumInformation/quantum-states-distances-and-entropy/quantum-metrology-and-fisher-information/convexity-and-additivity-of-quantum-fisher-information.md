# Convexity, additivity and purification bound for quantum Fisher information

Quantum Fisher information is additive on independent tensor-product states, $F_Q(\rho_\theta \otimes \sigma_\theta) = F_Q(\rho_\theta) + F_Q(\sigma_\theta)$, convex under parameter-independent mixing, and for unitary encodings equals both the infimum of pure-state QFI over smooth purifications and four times the convex roof of generator variance.

Let $\mathcal{H}, \mathcal{H}_1, \mathcal{H}_2$ be positive finite-dimensional complex Hilbert spaces and let $\rho_\theta, \sigma_\theta, \rho_\theta^{(x)}$ be $C^1$ one-parameter families of density operators on an open interval $I \subseteq \mathbb{R}$.

**(1) Additivity on tensor products.** $L_{\rho_\theta \otimes \sigma_\theta} = L_{\rho_\theta} \otimes I + I \otimes L_{\sigma_\theta}$, and therefore

$$
F_Q(\rho_\theta \otimes \sigma_\theta) = F_Q(\rho_\theta) + F_Q(\sigma_\theta).
$$

In particular, $F_Q(\rho_\theta^{\otimes N}) = N\, F_Q(\rho_\theta)$ for every integer $N \ge 1$.

**(2) Convexity.** For every finite probability distribution $(p_x)_{x \in X}$ independent of $\theta$,

$$
F_Q\!\left(\sum_{x \in X} p_x \rho_\theta^{(x)}\right) \le \sum_{x \in X} p_x\, F_Q\bigl(\rho_\theta^{(x)}\bigr).
$$

**(3) Purification and convex-roof characterizations.** (Fujiwara 2001; Tóth–Petz 2013; Tóth–Apellaniz 2014) For a unitary encoding $\rho_\theta = e^{-i\theta H}\rho e^{i\theta H}$ with Hermitian generator $H$,

$$
F_Q\bigl(e^{-i\theta H}\rho e^{i\theta H}\bigr) = \inf_{|\Psi_\theta\rangle} F_Q\bigl(|\Psi_\theta\rangle\langle\Psi_\theta|\bigr) = 4 \inf_{\{q_k, |\phi_k\rangle\}} \sum_k q_k \operatorname{Var}_{|\phi_k\rangle}(H),
$$

where the first infimum ranges over all smooth purifications $|\Psi_\theta\rangle$ of $\rho_\theta$ and the second ranges over all finite pure-state decompositions $\rho = \sum_k q_k |\phi_k\rangle\langle\phi_k|$.

## Proof sketch

For (1), check directly that $L_{\rho_\theta} \otimes I + I \otimes L_{\sigma_\theta}$ solves the SLD Lyapunov equation for $\rho_\theta \otimes \sigma_\theta$ and use $\operatorname{Tr}(\rho_\theta L_{\rho_\theta}) = \partial_\theta \operatorname{Tr}(\rho_\theta) = 0$. For (2), apply data-processing monotonicity to tracing out the classical flag register of $\sum_x p_x |x\rangle\langle x| \otimes \rho_\theta^{(x)}$. For (3), the purification equality follows from Uhlmann's theorem linking fidelity of mixed states to purifications combined with the infinitesimal Bures metric relation (Fujiwara 2001). For the convex-roof equality (Tóth–Petz 2013), convexity gives $F_Q(\rho_\theta) \le 4\sum_k q_k \operatorname{Var}_{|\phi_k\rangle}(H)$ for every ensemble, while equality is attained by constructing an explicit optimal ensemble from the eigenspaces of $L_\theta$ via Hughston–Jozsa–Wootters unitary reshuffling of the spectral decomposition of $\rho$.

## Depends on

- [Symmetric logarithmic derivative and quantum Fisher information](symmetric-logarithmic-derivative-and-quantum-fisher-information.md)

## Proof depends on

- [Data-processing monotonicity of quantum Fisher information](data-processing-monotonicity-of-quantum-fisher-information.md)
- [Quantum Fisher information as the infinitesimal Bures metric](quantum-fisher-information-as-infinitesimal-bures-metric.md)
- [Uhlmann's theorem in local-unitary form for arbitrary bipartite vectors](../density-matrices-and-fidelity/uhlmann-local-unitary-attainment.md)

## Sources

- A. Fujiwara, *Quantum channel identification problem*, Phys. Rev. A 63 (2001), 042304, Section II. <https://doi.org/10.1103/PhysRevA.63.042304>
- G. Tóth and D. Petz, *Extremal properties of the variance and the quantum Fisher information*, Phys. Rev. A 87 (2013), 032324, Section III. <https://doi.org/10.1103/PhysRevA.87.032324>
- G. Tóth and I. Apellaniz, *Quantum metrology from a quantum information science perspective*, J. Phys. A: Math. Theor. 47 (2014), 424006, Sections 2.3 and 3. <https://doi.org/10.1088/1751-8113/47/42/424006>
