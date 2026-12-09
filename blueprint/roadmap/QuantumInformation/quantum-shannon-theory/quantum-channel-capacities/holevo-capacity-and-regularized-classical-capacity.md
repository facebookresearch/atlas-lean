# Holevo capacity and regularized classical capacity of a quantum channel

The Holevo capacity $\chi(\Phi)$ is the maximum single-letter Holevo information of a quantum channel $\Phi$; because $\chi$ is superadditive on tensor products, the regularized limit $\chi_{\mathrm{reg}}(\Phi) = \lim_{n \to \infty} \frac{1}{n}\chi(\Phi^{\otimes n})$ always exists and governs asymptotic classical communication.

Let $\Phi : \mathcal{L}(\mathcal{H}_A) \to \mathcal{L}(\mathcal{H}_B)$ be a quantum channel between finite-dimensional complex Hilbert spaces of positive dimensions $d_A, d_B \ge 1$.

**(1) Holevo capacity.** (Watrous 2018, Section 8.1.1, Definition 8.8 and Theorem 8.10; Wilde 2017, Definition 13.3.1) The *Holevo capacity* (in bits) of $\Phi$ is

$$
\chi(\Phi) = \sup_{\{(p_x, \rho_x)\}} \left[ S\!\left(\sum_x p_x\, \Phi(\rho_x)\right) - \sum_x p_x\, S\bigl(\Phi(\rho_x)\bigr) \right],
$$

where the supremum runs over finite ensembles of density operators on $\mathcal{H}_A$. It satisfies $0 \le \chi(\Phi) \le \min(\log_2 d_A, \log_2 d_B)$, and by concavity of von Neumann entropy and Carathéodory's theorem the supremum is attained by an ensemble of at most $d_A^2$ pure input states.

**(2) Superadditivity and regularized limit.** For any two channels $\Phi_1, \Phi_2$, $\chi(\Phi_1 \otimes \Phi_2) \ge \chi(\Phi_1) + \chi(\Phi_2)$ (attained by product ensembles), and there exist channels with strict superadditivity $\chi(\Phi_1 \otimes \Phi_2) > \chi(\Phi_1) + \chi(\Phi_2)$ (Hastings 2009: random-unitary channels violate additivity of the minimum output entropy, and Shor's equivalence of the additivity conjectures then gives channels violating additivity of the Holevo capacity). By Fekete's superadditivity lemma applied to $a_n = \chi(\Phi^{\otimes n}) \le n\log_2 d_A$, the *regularized Holevo capacity*

$$
\chi_{\mathrm{reg}}(\Phi) = \lim_{n \to \infty} \frac{1}{n}\,\chi\bigl(\Phi^{\otimes n}\bigr) = \sup_{n \ge 1} \frac{1}{n}\,\chi\bigl(\Phi^{\otimes n}\bigr) \in \bigl[0,\, \min(\log_2 d_A, \log_2 d_B)\bigr]
$$

always exists and is finite.

## Depends on

- [Quantum channel](../../quantum-operations/quantum-channel.md)
- [Von Neumann entropy and Holevo information](../classical-quantum-information/von-neumann-entropy-and-holevo-information.md)

## Proof depends on

- [Basic properties of von Neumann entropy: bounds, additivity, subadditivity and Araki-Lieb](../classical-quantum-information/von-neumann-entropy-properties.md)
- [Holevo information as classical-quantum mutual information and its bounds](../classical-quantum-information/holevo-information-properties.md)

## Sources

- J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018 (author copy), Section 8.1.1, Definition 8.8 and Theorem 8.10. <https://cs.uwaterloo.ca/~watrous/TQI/TQI.pdf>
- M. M. Wilde, *Quantum Information Theory* (2nd ed.), Cambridge University Press, 2017, Definition 13.3.1. <https://doi.org/10.1017/9781316809976>
- M. B. Hastings, *Superadditivity of communication capacity using entangled inputs*, Nature Physics 5 (2009), 255–257. <https://doi.org/10.1038/nphys1224>
