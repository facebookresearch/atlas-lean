# Negative 3-hop worldline loop and exact average sign of the antiferromagnetic 3-spin triangle

The 3-spin antiferromagnetic triangle $H_\triangle = +\frac{1}{2}(X_1 X_2 + X_2 X_3 + X_3 X_1)$ has positive off-diagonal entries $+1/2$ in the computational $Z$-basis, yielding a negative 3-hop worldline loop product $(-1/2)^3 = -1/8$ (total order-3 sum $-\beta^3/8$) and decaying average sign.

Let $\mathcal{H} = (\mathbb{C}^2)^{\otimes 3}$ with computational $Z$-basis $\{|z_1 z_2 z_3\rangle : z_i \in \{0, 1\}\}$, and consider the **3-spin antiferromagnetic $XX$ triangle Hamiltonian**

$$
H_\triangle := +\frac{1}{2}\bigl(X_1 X_2 + X_2 X_3 + X_3 X_1\bigr).
$$

1. (Non-stoquasticity in the $Z$-basis) Every diagonal matrix element of $H_\triangle$ in the $Z$-basis is $0$, and every nonzero off-diagonal matrix element equals $+\frac{1}{2} > 0$, so $H_\triangle$ is non-stoquastic in the $Z$-basis (note that this sign problem is basis-dependent: global Hadamard conjugation $W^{\otimes 3}$ diagonalizes $H_\triangle$, whereas diagonal $Z$-sublattice rotations cannot cure it).
2. (Exact negative 3-hop worldline loop) Consider the closed 3-hop ordered worldline starting and ending at $|000\rangle$,

$$
|000\rangle \xrightarrow{X_1 X_2} |110\rangle \xrightarrow{X_2 X_3} |101\rangle \xrightarrow{X_3 X_1} |000\rangle.
$$

Its matrix-element product in the Dyson/SSE expansion of $e^{-\beta H_\triangle}$ is $\langle 000 | (-H_{31}) | 101 \rangle \langle 101 | (-H_{23}) | 110 \rangle \langle 110 | (-H_{12}) | 000 \rangle = (-1/2)^3 = -1/8 < 0$, so this single ordered 3-hop loop contributes $\frac{\beta^3}{3!}(-1/2)^3 = -\beta^3 / 48 < 0$; summing all $3! = 6$ bond orderings in $\frac{\beta^3}{3!}\langle 000 | (-H_\triangle)^3 | 000 \rangle$ gives the total order-$3$ weight $6 \cdot (-\beta^3 / 48) = (-\beta/2)^3 = -\beta^3 / 8 < 0$.
3. (Exact partition functions and average sign) For every $\beta > 0$, the eigenvalues of $H_\triangle$ are $+\frac{3}{2}$ (multiplicity $2$) and $-\frac{1}{2}$ (multiplicity $6$), whereas the bosonic reference $H_\triangle^{\mathrm{bos}} = -H_\triangle$ has eigenvalues $-\frac{3}{2}$ (multiplicity $2$) and $+\frac{1}{2}$ (multiplicity $6$). Hence

$$
Z(\beta) = 2 e^{-3\beta/2} + 6 e^{\beta/2}, \qquad Z_{\mathrm{bos}}(\beta) = 2 e^{3\beta/2} + 6 e^{-\beta/2}, \qquad \langle S \rangle(\beta) = \frac{Z(\beta)}{Z_{\mathrm{bos}}(\beta)} = \frac{3 e^{-\beta} + e^{-3\beta}}{1 + 3 e^{-2\beta}} \sim 3 e^{-\beta} \quad (\beta \to \infty).
$$

## Proof sketch

Each term $X_i X_j$ flips bits $i$ and $j$ with coefficient $+1/2$, establishing part 1 and giving the 3-hop cycle $|000\rangle \to |110\rangle \to |101\rangle \to |000\rangle$ with product $(-1/2)^3 = -1/8$ (and all $6$ permutations of the three bonds return $|000\rangle$ to itself, giving $\langle 000 | (-H_\triangle)^3 | 000 \rangle = -3/4$). In the $X$-eigenbasis $\{|+\rangle, |-\rangle\}^{\otimes 3}$ with eigenvalues $s_i \in \{\pm 1\}$, $H_\triangle$ is diagonal with energies $\frac{1}{2}(s_1 s_2 + s_2 s_3 + s_3 s_1) = \frac{1}{4}((s_1+s_2+s_3)^2 - 3)$, equaling $+3/2$ for $s_1 = s_2 = s_3$ ($2$ states) and $-1/2$ otherwise ($6$ states); negating gives the spectrum of $H_\triangle^{\mathrm{bos}}$ and the exact ratio $\langle S \rangle(\beta)$.

## Depends on

- [Stoquastic and termwise stoquastic Hamiltonians](stoquastic-hamiltonian-definition.md)
- [QMC average sign and bosonic free-energy difference](qmc-average-sign-and-free-energy-difference.md)
- [Pauli strings and the Pauli group modulo $i$ as a Heisenberg group](../../../../QuantumInformation/quantum-foundations/pauli-groups-and-clifford-observables/pauli-group-modulo-i.md)

## Proof depends on

- [Stoquastic and termwise stoquastic Hamiltonians](stoquastic-hamiltonian-definition.md)
- [QMC average sign and bosonic free-energy difference](qmc-average-sign-and-free-energy-difference.md)
- [Pauli strings and the Pauli group modulo $i$ as a Heisenberg group](../../../../QuantumInformation/quantum-foundations/pauli-groups-and-clifford-observables/pauli-group-modulo-i.md)

## Sources

- P. Henelius and A. W. Sandvik, *Sign problem in Monte Carlo simulations of frustrated quantum spin systems*, Physical Review B 62(2) (2000), 1102–1113, §II, [DOI:10.1103/PhysRevB.62.1102](https://doi.org/10.1103/PhysRevB.62.1102).
- M. Marvian, D. A. Lidar, and I. Hen, *On the computational complexity of curing non-stoquastic Hamiltonians*, Nature Communications 10 (2019), 1571, §Results, [DOI:10.1038/s41467-019-09501-6](https://doi.org/10.1038/s41467-019-09501-6).
- J. Klassen, M. Marvian, S. Piddock, M. Ioannou, I. Hen, and B. M. Terhal, *Hardness and ease of curing the sign problem for two-local qubit Hamiltonians*, SIAM Journal on Computing 49(6) (2020), 1332–1362, §1–§2, [DOI:10.1137/19M1287511](https://doi.org/10.1137/19M1287511).
