# Additivity and concavity of channel mutual information

The quantum mutual information of a channel, $I(\Phi) = \sup_\rho I(R:B)_{(\mathrm{id}_R \otimes \Phi)(|\psi_\rho\rangle\langle\psi_\rho|)}$, is concave in the input state $\rho$ and strictly additive under tensor products: $I(\Phi_1 \otimes \Phi_2) = I(\Phi_1) + I(\Phi_2)$ for all finite-dimensional quantum channels $\Phi_1, \Phi_2$, explaining why entanglement-assisted capacity needs no regularization.

Let $\Phi_1 : \mathcal{L}(\mathcal{H}_{A_1}) \to \mathcal{L}(\mathcal{H}_{B_1})$ and $\Phi_2 : \mathcal{L}(\mathcal{H}_{A_2}) \to \mathcal{L}(\mathcal{H}_{B_2})$ be quantum channels between positive finite-dimensional complex Hilbert spaces. For any channel $\Phi : \mathcal{L}(\mathcal{H}_A) \to \mathcal{L}(\mathcal{H}_B)$ and density operator $\rho$ on $\mathcal{H}_A$ with purification $|\psi_\rho\rangle \in \mathcal{H}_R \otimes \mathcal{H}_A$, define the *channel mutual information* (in nats)

$$
I(\rho, \Phi) = I(R : B)_{(\mathrm{id}_R \otimes \Phi)(|\psi_\rho\rangle\langle\psi_\rho|)} = S_{\mathrm{nat}}(\rho) + S_{\mathrm{nat}}\bigl(\Phi(\rho)\bigr) - S_{\mathrm{nat}}\bigl(\Phi^c(\rho)\bigr), \qquad I(\Phi) = \sup_\rho I(\rho, \Phi).
$$

(Adami–Cerf 1997; Bennett–Shor–Smolin–Thapliyal 2002, Appendix A; Wilde 2017, Theorem 13.4.1)

**(1) Concavity in the input state.** The functional $\rho \mapsto I(\rho, \Phi)$ is concave on the set of density operators on $\mathcal{H}_A$.

**(2) Tensor-product additivity.** For all quantum channels $\Phi_1, \Phi_2$,

$$
I(\Phi_1 \otimes \Phi_2) = I(\Phi_1) + I(\Phi_2).
$$

In particular, $\frac{1}{n} I(\Phi^{\otimes n}) = I(\Phi)$ for every integer $n \ge 1$.

## Proof sketch

For (1), given $\rho = \sum_x p_x \rho_x$ with purifications $|\psi_x\rangle \in \mathcal{H}_R \otimes \mathcal{H}_A$, form the classical-flag purification $|\Psi\rangle = \sum_x \sqrt{p_x}|x\rangle_{X_1}|x\rangle_{X_2}|\psi_x\rangle_{RA}$ of $\rho$ on $(X_1 X_2 R) A$ and send $A$ through $\Phi$; tracing out the classical registers $X_1, X_2$ preserves $S(B)$ and leaves $I(X_1 X_2 R : B) \ge I(R : B | X_1) = \sum_x p_x I(\rho_x, \Phi)$ by data processing of relative entropy under partial trace (strong subadditivity). For (2), product inputs immediately give $I(\Phi_1 \otimes \Phi_2) \ge I(\Phi_1) + I(\Phi_2)$. For the reverse inequality, let $|\psi_{R A_1 A_2}\rangle$ purify any bipartite input $\rho_{A_1 A_2}$ and set $\omega_{R B_1 B_2} = (\mathrm{id}_R \otimes \Phi_1 \otimes \Phi_2)(|\psi\rangle\langle\psi|)$. By the chain rule and subadditivity $S(B_1 B_2) \le S(B_1) + S(B_2)$ together with data processing of relative entropy under $\mathrm{id} \otimes \Phi_2$ (which gives $I(R B_1 : B_2)_\omega \le I(R A_1 : B_2)_{(\mathrm{id} \otimes \Phi_2)(\rho)}$),

$$
I(R : B_1 B_2)_\omega = I(R : B_1)_\omega + I(R : B_2 | B_1)_\omega \le I(R B_2 : B_1)_\omega + I(R B_1 : B_2)_\omega - I(B_1 : B_2)_\omega \le I(\rho_{A_1}, \Phi_1) + I(\rho_{A_2}, \Phi_2),
$$

where the last inequality applies data processing to drop $\Phi_2$ on $A_2$ in the first term and $\Phi_1$ on $A_1$ in the second, recognizing $R A_2$ as a purifying system for $\rho_{A_1}$ and $R A_1$ as a purifying system for $\rho_{A_2}$.

## Depends on

- [Quantum channel](../../quantum-operations/quantum-channel.md)
- [Quantum mutual information](../classical-quantum-information/quantum-mutual-information.md)
- [Complementary channel and coherent-information representation](coherent-information-and-complementary-channel.md)

## Proof depends on

- [Purification and unitary equivalence of purifications](../../quantum-foundations/purification-and-unitary-equivalence-of-purifications.md)
- [Data processing for quantum relative entropy under Kraus channels](../../quantum-states-distances-and-entropy/quantum-relative-entropy/relative-entropy-kraus-data-processing.md)
- [Monotonicity of quantum relative entropy under partial trace](../../quantum-states-distances-and-entropy/quantum-relative-entropy/relative-entropy-partial-trace-monotonicity.md)
- [Basic properties of von Neumann entropy: bounds, additivity, subadditivity and Araki-Lieb](../classical-quantum-information/von-neumann-entropy-properties.md)

## Sources

- C. Adami and N. J. Cerf, *von Neumann capacity of noisy quantum channels*, Phys. Rev. A 56 (1997), 3470–3483, Section III. <https://doi.org/10.1103/PhysRevA.56.3470>
- C. H. Bennett, P. W. Shor, J. A. Smolin and A. V. Thapliyal, *Entanglement-assisted capacity of a quantum channel and the reverse Shannon theorem*, IEEE Trans. Inform. Theory 48 (2002), 2637–2655, Appendix A. <https://doi.org/10.1109/TIT.2002.802612>
- M. M. Wilde, *Quantum Information Theory* (2nd ed.), Cambridge University Press, 2017, Theorem 13.4.1. <https://doi.org/10.1017/9781316809976>
