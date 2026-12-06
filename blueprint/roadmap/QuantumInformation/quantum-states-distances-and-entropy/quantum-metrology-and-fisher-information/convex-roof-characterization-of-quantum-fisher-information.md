# Convex-roof characterization of quantum Fisher information

For a unitary encoding $e^{-i\theta H}\rho e^{i\theta H}$, the quantum Fisher information is four times the convex roof of the variance of $H$.

Let $\mathcal{H}$ be a positive finite-dimensional complex Hilbert space, $\rho$ a density operator and $H$ a Hermitian operator on $\mathcal{H}$, and let $\rho_\theta = e^{-i\theta H}\rho e^{i\theta H}$.

(Yu 2013; conjectured by Tóth and Petz 2013) The quantum Fisher information satisfies

$$
F_Q(\rho_\theta) = 4 \inf_{\{q_k, |\phi_k\rangle\}} \sum_k q_k \operatorname{Var}_{|\phi_k\rangle}(H),
$$

where the infimum ranges over all finite pure-state decompositions $\rho = \sum_k q_k |\phi_k\rangle\langle\phi_k|$.

## Proof sketch

Convexity gives $F_Q(\rho_\theta) \le 4\sum_k q_k \operatorname{Var}_{|\phi_k\rangle}(H)$ for every decomposition. For equality, write $\rho = \sum_a \lambda_a |\psi_a\rangle\langle\psi_a|$ and let $Y_H = \sum_{a,b} \frac{2\sqrt{\lambda_a\lambda_b}}{\lambda_a + \lambda_b} H_{ab} |\psi_a\rangle\langle\psi_b|$ on the support of $\rho$; the pure-state decomposition obtained from the eigenvectors of $Y_H$ attains the quantum Fisher information.

## Depends on

- [Symmetric logarithmic derivative and quantum Fisher information](symmetric-logarithmic-derivative-and-quantum-fisher-information.md)
- [Quantum Fisher information of a pure unitary family](quantum-fisher-information-of-a-pure-unitary-family.md)

## Proof depends on

- [Convexity of quantum Fisher information](convexity-of-quantum-fisher-information.md)
- [Quantum Fisher information of a pure unitary family](quantum-fisher-information-of-a-pure-unitary-family.md)

## Sources

- S. Yu, *Quantum Fisher information as the convex roof of variance*, arXiv:1302.5311 (2013), Eqs. (1)–(5). <https://arxiv.org/abs/1302.5311>
- G. Tóth and D. Petz, *Extremal properties of the variance and the quantum Fisher information*, Phys. Rev. A 87 (2013), 032324, Section III, Theorem 2 (the rank-2 case) and Conjecture 1. <https://doi.org/10.1103/PhysRevA.87.032324>
- G. Tóth and I. Apellaniz, *Quantum metrology from a quantum information science perspective*, J. Phys. A: Math. Theor. 47 (2014), 424006, Section 4.2 (numbered as in arXiv:1405.4878v4). <https://doi.org/10.1088/1751-8113/47/42/424006>
