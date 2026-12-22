# Pauli-weight scaling of Jordan–Wigner and Bravyi–Kitaev fermion encodings

Jordan–Wigner and Bravyi–Kitaev both map each of the $2N$ Majorana operators of $N$ fermionic modes to a single $N$-qubit Pauli string, with exponentially different locality: Jordan–Wigner has worst-case Majorana weight $N$, whereas Bravyi–Kitaev's Fenwick-tree encoding gives Majorana weight $O(\log N)$.

Let $N \ge 2$ be the number of fermionic spin-orbitals with creation and annihilation operators $a_j^\dagger, a_j$ ($j \in \{0, \dots, N-1\}$) obeying the canonical anticommutation relations $\{a_j, a_k^\dagger\} = \delta_{jk} I$ and $\{a_j, a_k\} = 0$, and let $c_{2j} = a_j + a_j^\dagger$ and $c_{2j+1} = -i(a_j - a_j^\dagger)$ be the $2N$ Hermitian Majorana operators ($\{c_p, c_q\} = 2\delta_{pq} I$). Define the *Pauli weight* of a Pauli string $P \in \{I, X, Y, Z\}^{\otimes N}$ to be the number of qubits on which it acts non-trivially (not $I$). Modes and qubits are numbered from $0$ here: mode $j$ and qubit $j$ are mode $j+1$ and qubit $j+1$ in the definitions of the Jordan–Wigner and Bravyi–Kitaev transformations, and $a_j^\dagger$, $a_j$ are the operators $a_{j+1}^\dagger$, $a_{j+1}$ that these definitions transport, which act on the occupation states $|n_0 \cdots n_{N-1}\rangle$, $n_l \in \{0, 1\}$, with the sign $(-1)^{\sum_{l<j} n_l}$ that counts the occupied modes below $j$.

(Jordan–Wigner 1928; Bravyi–Kitaev 2002, Section 3; Seeley–Richard–Love 2012, Sections III–V)

**(1) Linear worst-case weight of Jordan–Wigner.** Under the Jordan–Wigner transformation $c_{2j} = Z_0 \cdots Z_{j-1} X_j$ and $c_{2j+1} = Z_0 \cdots Z_{j-1} Y_j$, the Majorana operators on mode $j$ have exact Pauli weight $j + 1$, giving worst-case weight $N$.

**(2) Logarithmic worst-case weight of Bravyi–Kitaev.** Under the Bravyi–Kitaev transformation (for $N = 2^r$, $r \ge 1$, storing partial sums of occupation numbers modulo $2$ via the $N \times N$ binary Fenwick matrix $\beta_N$ with inverse $\beta_N^{-1}$ over $\mathbb{F}_2$), each mode $j$ has an update set $U(j)$, a parity set $P(j)$, and a flip set $F(j)$ determined by the binary tree of depth $r = \log_2 N$, where $F(j)$ consists of the qubits $k < j$ with $[\beta_N^{-1}]_{jk} = 1$, whose stored sums add up to the part of the sum stored on qubit $j$ that comes from modes other than $j$ (it is empty for even $j$): for $N = 2^r$, every Majorana operator $c_{2j}, c_{2j+1}$ is a single Pauli string acting nontrivially only on $\{j\} \cup U(j) \cup P(j)$ (respectively $\{j\} \cup U(j) \cup (P(j) \setminus F(j))$), and the update and parity sets have size $O(\log N)$, so $\operatorname{wt}(c_{2j}), \operatorname{wt}(c_{2j+1}) = O(\log N)$.

The single-string statement is for Majoranas only: a general fermionic operator is a sum of Pauli strings, already $a_0 = (X_0 + iY_0)/2$ under Jordan–Wigner (Seeley–Richard–Love, Eq. (13), at $j = 0$).

## Proof sketch

In Jordan–Wigner, direct inspection of $Z_0 \cdots Z_{j-1} X_j$ counts $j$ trailing $Z$ factors plus $X_j$, giving weight $j + 1 \le N$. In Bravyi–Kitaev with $N = 2^r$, using $0$-based indexing with lower-triangular Fenwick matrix $\beta_{2^r}$ defined recursively by $\beta_1 = (1)$ and $\beta_{2^{k+1}} = \begin{pmatrix} \beta_{2^k} & 0 \\ E_{2^k} & \beta_{2^k} \end{pmatrix}$ over $\mathbb{F}_2$, where the lower-left block $E_{2^k}$ is the $2^k \times 2^k$ matrix that is zero except for its last row, which is all ones (Seeley–Richard–Love, Fig. 2, drawn with the highest index first as the labels of Eq. (29) show) ($\beta_{2^r}$ is the matrix $\beta_{r+1}$ of the Bravyi–Kitaev transformation page with rows and columns numbered from $0$), write $j \in \{0, \dots, 2^r - 1\}$ in binary as $j = \sum_{b=0}^{r-1} j_b 2^b$. The update indices strictly above $j$ are obtained by replacing a $0$-bit $j_b = 0$ and all lower bits with $1$ (one index per $0$-bit of $j$), while the parity indices strictly below $j$ are obtained by turning off a $1$-bit $j_b = 1$ and setting all lower bits to $1$ (one index per $1$-bit of $j$); hence every bit position $b \in \{0, \dots, r - 1\}$ contributes at most one element to $U(j)$ (if $j_b = 0$) or to $P(j)$ (if $j_b = 1$), never both, so $|U(j) \cup P(j)| = O(\log N)$ (Seeley–Richard–Love 2012, Section IV for the three sets, Section V.A for the sizes of $P(j)$ and $U(j)$, and Eqs. (39)–(40) of Section V for the operators).

## Depends on

- [Jordan–Wigner transformation](jordan-wigner-transformation.md)
- [Bravyi–Kitaev transformation](bravyi-kitaev-transformation.md)
- [Canonical anticommutation relations](../../../Physics/quantum-mechanics/finite-fermionic-fock-space/canonical-anticommutation-relations.md)
- [The Pauli group on $n$ qubits](../../../QuantumInformation/quantum-error-correction/stabilizer-formalism/pauli-group-on-n-qubits.md)

## Proof depends on

- [Jordan–Wigner transformation](jordan-wigner-transformation.md)
- [Bravyi–Kitaev transformation](bravyi-kitaev-transformation.md)

## Sources

- S. B. Bravyi and A. Yu. Kitaev, *Fermionic quantum computation*, Ann. Phys. 298 (2002), 210–226, Section 3. <https://doi.org/10.1006/aphy.2002.6254>
- J. T. Seeley, M. J. Richard and P. J. Love, *The Bravyi–Kitaev transformation for quantum computation of electronic structure*, J. Chem. Phys. 137 (2012), 224109, <https://doi.org/10.1063/1.4768229>; numbers from arXiv:1208.5986v1, Section II.A with Eqs. (1)–(4) (the sign of $a_j^\dagger$ and $a_j$), Section III.B with Eq. (23) and Fig. 2 (the matrix), Section IV (the parity, update and flip sets) and Section V with Eqs. (39)–(40) (the operators). <https://arxiv.org/abs/1208.5986v1>
- P. Jordan and E. Wigner, *Über das Paulische Äquivalenzverbot*, Z. Phys. 47 (1928), 631–651. <https://doi.org/10.1007/BF01331938>
