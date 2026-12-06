# Convex-roof characterization of quantum Fisher information

For a unitary encoding $e^{-i\theta H}\rho e^{i\theta H}$, the quantum Fisher information is four times the convex roof of the variance of $H$.

Let $\mathcal{H}$ be a positive finite-dimensional complex Hilbert space, $\rho$ a density operator and $H$ a Hermitian operator on $\mathcal{H}$, and let $\rho_\theta = e^{-i\theta H}\rho e^{i\theta H}$.

(Tóth–Petz 2013) The quantum Fisher information satisfies

$$
F_Q(\rho_\theta) = 4 \inf_{\{q_k, |\phi_k\rangle\}} \sum_k q_k \operatorname{Var}_{|\phi_k\rangle}(H),
$$

where the infimum ranges over all finite pure-state decompositions $\rho = \sum_k q_k |\phi_k\rangle\langle\phi_k|$.

## Proof sketch

Convexity gives $F_Q(\rho_\theta) \le 4\sum_k q_k \operatorname{Var}_{|\phi_k\rangle}(H)$ for every decomposition; equality is attained by an explicit decomposition built from the eigenspaces of the symmetric logarithmic derivative by a unitary reshuffling of the spectral decomposition of $\rho$.

## Depends on

- [Symmetric logarithmic derivative and quantum Fisher information](symmetric-logarithmic-derivative-and-quantum-fisher-information.md)
- [Quantum Fisher information of a pure unitary family](quantum-fisher-information-of-a-pure-unitary-family.md)

## Proof depends on

- [Convexity of quantum Fisher information](convexity-of-quantum-fisher-information.md)
- [Quantum Fisher information of a pure unitary family](quantum-fisher-information-of-a-pure-unitary-family.md)

## Sources

- G. Tóth and D. Petz, *Extremal properties of the variance and the quantum Fisher information*, Phys. Rev. A 87 (2013), 032324, Section III. <https://doi.org/10.1103/PhysRevA.87.032324>
- G. Tóth and I. Apellaniz, *Quantum metrology from a quantum information science perspective*, J. Phys. A: Math. Theor. 47 (2014), 424006, Sections 2.3 and 3. <https://doi.org/10.1088/1751-8113/47/42/424006>
