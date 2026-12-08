# No-go theorem for continuous bias-preserving CNOT on two-level qubits

On two strictly two-level qubits ($\mathbb{C}^2 \otimes \mathbb{C}^2$), the normalizer of the diagonal $Z$-error algebra $\mathcal{A}_Z^{(2)}$ in $U(4)$ is the disconnected monomial group $S_4 \ltimes U(1)^4$, whose identity component is $U(1)^4$; hence no continuous unitary path from $I$ to $\mathrm{CNOT}$ can preserve pure $Z$-noise bias at every intermediate time.

Let $\mathcal{H} = \mathbb{C}^2 \otimes \mathbb{C}^2$ be a pair of strictly two-level qubits with computational basis $\{|00\rangle, |01\rangle, |10\rangle, |11\rangle\}$ and diagonal $Z$-error algebra $\mathcal{A}_Z^{(2)} = \operatorname{span}_{\mathbb{C}}\{I, Z_1, Z_2, Z_1 Z_2\}$.

**(Theorem, Guillaud–Mirrahimi 2019, Section III.B and Appendix A).**

**(1) Structure of the bias-preserving unitary subgroup.** Let $N_{U(4)}(\mathcal{A}_Z^{(2)}) := \{U \in U(4) : U \mathcal{A}_Z^{(2)} U^\dagger = \mathcal{A}_Z^{(2)}\}$ be the subgroup of two-qubit unitaries preserving the $Z$-error algebra. Then

$$
N_{U(4)}\bigl(\mathcal{A}_Z^{(2)}\bigr) = \{P_\pi D : \pi \in S_4,\; D \in U(1)^4\} \cong S_4 \ltimes U(1)^4,
$$

where $P_\pi$ is the permutation matrix of $\pi \in S_4$ in the computational basis and $U(1)^4$ is the group of diagonal unitaries. Consequently, $N_{U(4)}(\mathcal{A}_Z^{(2)})$ has $24$ pairwise-disjoint connected components indexed by $\pi \in S_4$, and its identity component is purely diagonal ($U(1)^4$).

**(2) Topological obstruction for continuous $\mathrm{CNOT}$.** Although $\mathrm{CNOT}_{1 \to 2} \in N_{U(4)}(\mathcal{A}_Z^{(2)})$ (since $\mathrm{CNOT}\, Z_1\, \mathrm{CNOT} = Z_1$ and $\mathrm{CNOT}\, Z_2\, \mathrm{CNOT} = Z_1 Z_2$), its underlying permutation $\pi = (|10\rangle \leftrightarrow |11\rangle) \neq \mathrm{id}$ lies outside the identity component $U(1)^4$. Therefore, for *every* continuous unitary path $t \mapsto U(t) \in U(4)$ ($t \in [0, T]$) with $U(0) = I$ and $U(T) = \mathrm{CNOT}_{1 \to 2}$, there exists an intermediate time $t^* \in (0, T)$ such that

$$
U(T) U(t^*)^\dagger\, Z_2\, U(t^*) U(T)^\dagger \notin \mathcal{A}_Z^{(2)};
$$

that is, a $Z_2$ error occurring at time $t^*$ necessarily propagates to an error with a nonzero $X$ or $Y$ component at the output. The identical obstruction applies to every nontrivial computational-basis permutation gate on $n$ strictly two-level qubits, including single-qubit $X$ and three-qubit Toffoli ($\mathrm{CCX}$).

## Proof sketch

A unitary $U \in U(4)$ satisfies $U \mathcal{A}_Z^{(2)} U^\dagger = \mathcal{A}_Z^{(2)}$ iff conjugation by $U$ permutes the four minimal projections $\{|xy\rangle\langle xy| : x, y \in \{0, 1\}\}$ of $\mathcal{A}_Z^{(2)}$, which holds iff $U = P_\pi D$ for a unique $\pi \in S_4$ and $D \in U(1)^4$. Since $S_4$ is discrete and $U(1)^4$ is connected, the identity component is $U(1)^4$.

For the specific operator $Z_2$, let $V(t) := U(T) U(t)^\dagger$ ($V(0) = \mathrm{CNOT}$, $V(T) = I$). A Hermitian involution $V(t) Z_2 V(t)^\dagger$ is diagonal (lies in $\mathcal{A}_Z^{(2)}$) iff $V(t)$ maps the $+1$-eigenspace of $Z_2$, namely $E_+ := \operatorname{span}\{|00\rangle, |10\rangle\}$, onto one of the $\binom{4}{2} = 6$ two-dimensional coordinate planes $\operatorname{span}\{|a\rangle, |b\rangle\}$ of the computational basis. Because the set of six coordinate planes is discrete in the Grassmannian $\operatorname{Gr}(2, \mathbb{C}^4)$, if $V(t) Z_2 V(t)^\dagger \in \mathcal{A}_Z^{(2)}$ held for all $t \in [0, T]$, then $t \mapsto V(t)(E_+)$ would be constant on $[0, T]$. However, $V(T)(E_+) = E_+ = \operatorname{span}\{|00\rangle, |10\rangle\}$ whereas $V(0)(E_+) = \mathrm{CNOT}(E_+) = \operatorname{span}\{|00\rangle, |11\rangle\} \neq E_+$, a contradiction. Hence some $t^* \in (0, T)$ satisfies $V(t^*) Z_2 V(t^*)^\dagger \notin \mathcal{A}_Z^{(2)}$.

## Depends on

- [Bias-preserving quantum gate and continuous evolution](bias-preserving-quantum-gate-and-channel.md)
- [Conjugation of Pauli operators by $H$, $S$ and CNOT](../../clifford-group/conjugation-of-pauli-operators-by-h-s-and-cnot.md)

## Proof depends on

- [Bias-preserving quantum gate and continuous evolution](bias-preserving-quantum-gate-and-channel.md)
- [Conjugation of Pauli operators by $H$, $S$ and CNOT](../../clifford-group/conjugation-of-pauli-operators-by-h-s-and-cnot.md)

## Sources

- J. Guillaud and M. Mirrahimi, *Repetition cat qubits for fault-tolerant quantum computation*, Phys. Rev. X 9 (2019), 041053, Section III.B and Appendix A. [https://doi.org/10.1103/PhysRevX.9.041053](https://doi.org/10.1103/PhysRevX.9.041053)
- S. Puri et al., *Bias-preserving gates with stabilized cat qubits*, Sci. Adv. 6 (2020), eaay5901, Section 1. [https://doi.org/10.1126/sciadv.aay5901](https://doi.org/10.1126/sciadv.aay5901)
