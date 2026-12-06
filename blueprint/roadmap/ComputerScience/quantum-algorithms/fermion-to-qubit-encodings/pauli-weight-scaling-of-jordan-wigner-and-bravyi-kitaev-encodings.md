# Pauli-weight scaling of Jordan–Wigner and Bravyi–Kitaev fermion encodings

Jordan–Wigner and Bravyi–Kitaev both map $N$-mode fermionic operators to $N$-qubit Pauli strings, but with exponentially different locality: Jordan–Wigner has worst-case Pauli weight $N$, whereas Bravyi–Kitaev's Fenwick-tree encoding bounds every Majorana operator weight by $\lceil \log_2 N \rceil + 1 = O(\log N)$.

Let $N \ge 2$ be the number of fermionic spin-orbitals with creation and annihilation operators $a_j^\dagger, a_j$ ($j \in \{0, \dots, N-1\}$) obeying the canonical anticommutation relations $\{a_j, a_k^\dagger\} = \delta_{jk} I$ and $\{a_j, a_k\} = 0$, and let $c_{2j} = a_j + a_j^\dagger$ and $c_{2j+1} = -i(a_j - a_j^\dagger)$ be the $2N$ Hermitian Majorana operators ($\{c_p, c_q\} = 2\delta_{pq} I$). Define the *Pauli weight* of a Pauli string $P \in \{I, X, Y, Z\}^{\otimes N}$ to be the number of qubits on which it acts non-trivially (not $I$).

(Jordan–Wigner 1928; Bravyi–Kitaev 2002, Section 3; Seeley–Richard–Love 2012, Section III)

**(1) Linear worst-case weight of Jordan–Wigner.** Under the Jordan–Wigner transformation $c_{2j} = Z_0 \cdots Z_{j-1} X_j$ and $c_{2j+1} = Z_0 \cdots Z_{j-1} Y_j$, the Majorana operators on mode $j$ have exact Pauli weight $j + 1$, giving worst-case weight $N$ and average weight $(N + 1)/2 = \Theta(N)$.

**(2) Logarithmic worst-case weight of Bravyi–Kitaev.** Under the Bravyi–Kitaev transformation (for $N = 2^r$, $r \ge 1$, storing partial sums of occupation numbers modulo $2$ via the $N \times N$ binary Fenwick matrix $\beta_N$ with inverse $\beta_N^{-1}$ over $\mathbb{F}_2$), each mode $j$ has an update set $U(j)$, a parity set $P(j)$, and a flip set $F(j)$ determined by the binary tree of depth $r = \log_2 N$: for $N = 2^r$, every Majorana operator $c_{2j}, c_{2j+1}$ is a single Pauli string acting nontrivially only on $\{j\} \cup U(j) \cup P(j)$ (respectively $\{j\} \cup U(j) \cup (P(j) \setminus F(j))$), whose cardinality is bounded by

$$
\operatorname{wt}(c_{2j}),\; \operatorname{wt}(c_{2j+1}) \le r + 1 = \log_2 N + 1 \qquad (\text{and } \le \lceil \log_2 N \rceil + 1 \text{ for general } N \ge 2),
$$

an exponential reduction from $O(N)$ to $O(\log N)$ Pauli weight per fermionic operator (and hence per $2$-body chemistry term $a_p^\dagger a_q^\dagger a_r a_s$).

## Proof sketch

In Jordan–Wigner, direct inspection of $Z_0 \cdots Z_{j-1} X_j$ counts $j$ trailing $Z$ factors plus $X_j$, giving weight $j + 1 \le N$. In Bravyi–Kitaev with $N = 2^r$, using $0$-based indexing with lower-triangular Fenwick matrix $\beta_{2^r}$ defined recursively by $\beta_1 = (1)$ and $\beta_{2^{k+1}} = \begin{pmatrix} \beta_{2^k} & 0 \\ \mathbf{1}^T & \beta_{2^k} \end{pmatrix}$ over $\mathbb{F}_2$ (reverse-indexed relative to the $1$-based upper-triangular convention), write $j \in \{0, \dots, 2^r - 1\}$ in binary as $j = \sum_{b=0}^{r-1} j_b 2^b$. The update indices strictly above $j$ are obtained by replacing a $0$-bit $j_b = 0$ and all lower bits with $1$ (one index per $0$-bit of $j$), while the parity indices strictly below $j$ are obtained by turning off a $1$-bit $j_b = 1$ and setting all lower bits to $1$ (one index per $1$-bit of $j$); hence every bit position $b \in \{0, \dots, r - 1\}$ contributes at most one element to $U(j)$ (if $j_b = 0$) or to $P(j)$ (if $j_b = 1$), never both, proving $|U(j) \cup P(j)| \le r$ and $|\{j\} \cup U(j) \cup P(j)| \le r + 1 = \log_2 N + 1$ (and $|F(j)| \le r$ similarly, Seeley–Richard–Love 2012, Section III). Padding general $N$ to $2^{\lceil \log_2 N \rceil}$ yields $\le \lceil \log_2 N \rceil + 1$.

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
- J. T. Seeley, M. J. Richard and P. J. Love, *The Bravyi–Kitaev transformation for quantum computation of electronic structure*, J. Chem. Phys. 137 (2012), 224109, Section III. <https://doi.org/10.1063/1.4768229>
- P. Jordan and E. Wigner, *Über das Paulische Äquivalenzverbot*, Z. Phys. 47 (1928), 631–651. <https://doi.org/10.1007/BF01331938>
