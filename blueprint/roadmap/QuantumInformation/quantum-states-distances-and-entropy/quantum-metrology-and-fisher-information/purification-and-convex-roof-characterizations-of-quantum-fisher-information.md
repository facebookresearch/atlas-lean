# Purification and convex-roof characterizations of quantum Fisher information

For a unitary encoding $e^{-i\theta H}\rho e^{i\theta H}$, the quantum Fisher information equals the least pure-state quantum Fisher information over smooth purifications and four times the convex roof of the variance of $H$.

Let $\mathcal{H}$ be a positive finite-dimensional complex Hilbert space, $\rho$ a density operator and $H$ a Hermitian operator on $\mathcal{H}$.

(Fujiwara 2001; Tóth–Petz 2013; Tóth–Apellaniz 2014) For a unitary encoding $\rho_\theta = e^{-i\theta H}\rho e^{i\theta H}$ with Hermitian generator $H$,

$$
F_Q\bigl(e^{-i\theta H}\rho e^{i\theta H}\bigr) = \inf_{|\Psi_\theta\rangle} F_Q\bigl(|\Psi_\theta\rangle\langle\Psi_\theta|\bigr) = 4 \inf_{\{q_k, |\phi_k\rangle\}} \sum_k q_k \operatorname{Var}_{|\phi_k\rangle}(H),
$$

where the first infimum ranges over all smooth purifications $|\Psi_\theta\rangle$ of $\rho_\theta$ and the second ranges over all finite pure-state decompositions $\rho = \sum_k q_k |\phi_k\rangle\langle\phi_k|$.

## Proof sketch

The purification equality follows from Uhlmann's theorem linking fidelity of mixed states to purifications combined with the infinitesimal Bures metric relation (Fujiwara 2001). For the convex-roof equality (Tóth–Petz 2013), convexity gives $F_Q(\rho_\theta) \le 4\sum_k q_k \operatorname{Var}_{|\phi_k\rangle}(H)$ for every ensemble, while equality is attained by an explicit optimal ensemble built from the eigenspaces of $L_\theta$ via Hughston–Jozsa–Wootters unitary reshuffling of the spectral decomposition of $\rho$.

## Depends on

- [Symmetric logarithmic derivative and quantum Fisher information](symmetric-logarithmic-derivative-and-quantum-fisher-information.md)
- [Quantum Fisher information of a pure unitary family](quantum-fisher-information-of-a-pure-unitary-family.md)

## Proof depends on

- [Convexity of quantum Fisher information](convexity-of-quantum-fisher-information.md)
- [Quantum Fisher information as the infinitesimal Bures metric](quantum-fisher-information-as-infinitesimal-bures-metric.md)
- [Uhlmann's theorem in local-unitary form for arbitrary bipartite vectors](../density-matrices-and-fidelity/uhlmann-local-unitary-attainment.md)

## Sources

- A. Fujiwara, *Quantum channel identification problem*, Phys. Rev. A 63 (2001), 042304, Section II. <https://doi.org/10.1103/PhysRevA.63.042304>
- G. Tóth and D. Petz, *Extremal properties of the variance and the quantum Fisher information*, Phys. Rev. A 87 (2013), 032324, Section III. <https://doi.org/10.1103/PhysRevA.87.032324>
- G. Tóth and I. Apellaniz, *Quantum metrology from a quantum information science perspective*, J. Phys. A: Math. Theor. 47 (2014), 424006, Sections 2.3 and 3. <https://doi.org/10.1088/1751-8113/47/42/424006>
