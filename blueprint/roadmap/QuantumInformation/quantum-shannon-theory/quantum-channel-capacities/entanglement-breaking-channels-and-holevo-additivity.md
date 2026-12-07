# Entanglement-breaking channels, measure-and-prepare form and Holevo additivity

A quantum channel $\Phi$ is entanglement-breaking if $(\mathrm{id} \otimes \Phi)(\rho)$ is separable for every bipartite state $\rho$, equivalently if $\Phi$ has measure-and-prepare form $\Phi(X) = \sum_k \operatorname{Tr}(M_k X)\,\sigma_k$; every entanglement-breaking channel satisfies Shor's additivity $\chi(\Phi \otimes \Psi) = \chi(\Phi) + \chi(\Psi)$ and has zero quantum capacity.

Let $\Phi : \mathcal{L}(\mathcal{H}_A) \to \mathcal{L}(\mathcal{H}_B)$ be a quantum channel between positive finite-dimensional complex Hilbert spaces.

**(1) Equivalent characterizations.** (Horodecki–Shor–Ruskai 2003, Theorem 4; Watrous 2018, Section 6.4, Exercise 6.1) The following four conditions are equivalent:
- $(\mathrm{id}_R \otimes \Phi)(\rho_{RA})$ is separable for every finite-dimensional reference $\mathcal{H}_R$ and state $\rho_{RA}$;
- the normalized Choi state $(\mathrm{id}_A \otimes \Phi)(|\Phi_{d_A}\rangle\langle\Phi_{d_A}|)$ is separable;
- $\Phi$ admits a *measure-and-prepare (Holevo) representation* $\Phi(X) = \sum_{k=1}^m \operatorname{Tr}(M_k X)\,\sigma_k$ for some finite POVM $\{M_k\}$ on $\mathcal{H}_A$ and density operators $\sigma_k$ on $\mathcal{H}_B$;
- $\Phi$ admits a Kraus representation $\Phi(X) = \sum_j K_j X K_j^*$ in which every Kraus operator $K_j$ has rank $1$.

**(2) Shor's Holevo additivity and zero quantum capacity.** (Shor 2002, Theorem 2; Horodecki–Shor–Ruskai 2003) For every entanglement-breaking channel $\Phi$ and *every* quantum channel $\Psi$,

$$
\chi(\Phi \otimes \Psi) = \chi(\Phi) + \chi(\Psi), \qquad \text{hence } C(\Phi) = \chi(\Phi).
$$

Moreover, every entanglement-breaking channel is antidegradable (Wilde 2017, Exercise 13.5.7) and therefore has zero quantum capacity: $Q(\Phi) = 0$.

## Proof sketch

Equivalence of the four characterizations follows by expanding a separable Choi state as $\sum_k p_k \tau_k^T \otimes \sigma_k$, setting $M_k = d_A p_k \tau_k$ (which satisfies $\sum_k M_k = I_A$ because $\Phi$ is trace-preserving), and factorizing each rank-$1$ POVM element into rank-$1$ Kraus operators. For Shor's additivity, given any joint input ensemble $\{(p_j, \rho_j)\}$ for $\Phi \otimes \Psi$, apply the measure-and-prepare representation $\Phi = \sum_k \operatorname{Tr}(M_k\,\cdot\,)\sigma_k$ to condition the $\Psi$-subsystem on classical outcome $k$, and apply subadditivity of von Neumann entropy and concavity of conditional entropy to bound $\chi(\{p_j, (\Phi \otimes \Psi)(\rho_j)\}) \le \chi(\Phi) + \chi(\Psi)$. Antidegradability follows directly from the rank-$1$ Kraus dilation $V|\psi\rangle = \sum_j (K_j|\psi\rangle)_B \otimes |j\rangle_E$: writing $K_j = |\phi_j\rangle\langle u_j|$, the classical measurement $\mathcal{A}(Y) = \sum_j \langle j | Y | j \rangle\, |\phi_j\rangle\langle\phi_j|$ on $E$ satisfies $\mathcal{A} \circ \Phi^c = \Phi$, so $Q(\Phi) = 0$.

## Depends on

- [Separable states: convexity, entangled mixed states and Schmidt rank one](../../quantum-states-distances-and-entropy/remaining-clauses-of-separable-states.md)
- [Holevo capacity and regularized classical capacity of a quantum channel](holevo-capacity-and-regularized-classical-capacity.md)
- [Positive-operator-valued measurements and the Born rule](../../quantum-operations/povms-and-measurement-readout/povm-and-born-rule.md)
- [Degradable channels, single-letter quantum capacity and the erasure channel](degradable-channels-and-single-letter-quantum-capacity.md)

## Proof depends on

- [Holevo–Schumacher–Westmoreland (HSW) classical capacity theorem](holevo-schumacher-westmoreland-classical-capacity-theorem.md)
- [Concavity of quantum conditional entropy](../entropic-inequalities-and-recovery/concavity-of-quantum-conditional-entropy.md)
- [Basic properties of von Neumann entropy: bounds, additivity, subadditivity and Araki-Lieb](../classical-quantum-information/von-neumann-entropy-properties.md)
- [Degradable channels, single-letter quantum capacity and the erasure channel](degradable-channels-and-single-letter-quantum-capacity.md)

## Sources

- M. Horodecki, P. W. Shor and M. B. Ruskai, *Entanglement breaking channels*, Rev. Math. Phys. 15 (2003), 629–641, Theorem 4. <https://doi.org/10.1142/S0129055X03001709>
- P. W. Shor, *Additivity of the classical capacity of entanglement-breaking quantum channels*, J. Math. Phys. 43 (2002), 4334–4340, Theorem 2. <https://doi.org/10.1063/1.1498000>
- J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018 (author copy), Section 6.4, Exercise 6.1. <https://cs.uwaterloo.ca/~watrous/TQI/TQI.pdf>
- M. M. Wilde, *Quantum Information Theory* (2nd ed.), Cambridge University Press, 2017, Exercise 13.5.7. <https://doi.org/10.1017/9781316809976>
