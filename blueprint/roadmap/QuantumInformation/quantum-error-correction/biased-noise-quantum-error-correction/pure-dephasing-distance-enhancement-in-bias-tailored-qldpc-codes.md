# Pure-dephasing syndrome decoupling and distance lower bound in bias-tailored qLDPC codes

Under pure $Z$-noise, the $XZZX$-deformed hypergraph-product code $\operatorname{HGP}_{XZ}(H_1, H_2)$ decouples into $n_2$ independent copies of the classical code $H_1$ and $m_2$ copies of $H_1^T$, giving the pure-$Z$ distance lower bound $d_Z(\operatorname{HGP}_{XZ}(H_1, H_2)) \ge \min(d(H_1), d(H_1^T))$ independently of $H_2$.

Let $\operatorname{HGP}_{XZ}(H_1, H_2)$ be the bias-tailored hypergraph-product code formed from classical parity-check matrices $H_1 \in \mathbb{F}_2^{m_1 \times n_1}$ and $H_2 \in \mathbb{F}_2^{m_2 \times n_2}$ by applying Hadamard gates to the right qubit block $Q_R$. For any binary matrix $H$, denote by $d(H) := \min\{\operatorname{wt}(x) : x \in \ker(H) \setminus \{0\}\}$ the classical minimum distance (with $d(H) = \infty$ if $\ker(H) = \{0\}$).

**(Theorem, Roffe et al. 2023, Section 3).**

**(1) Block-diagonal pure-$Z$ syndrome map.** A pure-$Z$ error vector $e_Z = (e_{Z, L}, e_{Z, R}) \in \mathbb{F}_2^{n_1 n_2} \times \mathbb{F}_2^{m_1 m_2}$ triggers syndromes determined exclusively by the $X$-component $H_X'$ of the deformed check matrix:

$$
s(e_Z) = H_X' e_Z^T = \begin{pmatrix} (H_1 \otimes I_{n_2})\, e_{Z, L}^T \\ (H_1^T \otimes I_{m_2})\, e_{Z, R}^T \end{pmatrix}.
$$

Consequently, under pure $Z$-noise, decoding $\operatorname{HGP}_{XZ}(H_1, H_2)$ decouples identically into $n_2$ independent classical decodings of $H_1$ on $Q_L$ and $m_2$ independent classical decodings of $H_1^T$ on $Q_R$, while pure $X$-noise symmetrically decouples into copies of $H_2$ and $H_2^T$.

**(2) Pure-$Z$ distance lower bound and equality condition.** Every nontrivial pure-$Z$ logical operator lies in $\ker(H_X') \setminus \mathcal{S}_Z^{\mathrm{pure}}$ (where $\mathcal{S}_Z^{\mathrm{pure}}$ is the subgroup of pure-$Z$ stabilizers, which can be nontrivial via combinations $(x \otimes y^T) H_Z'$ with $x \in \ker(H_1)$ or $\ker(H_1^T)$), yielding the exact lower bound

$$
d_Z\bigl(\operatorname{HGP}_{XZ}(H_1, H_2)\bigr) \ge \min\bigl(d(H_1),\, d(H_1^T)\bigr),
$$

which depends solely on $H_1$ and equals $d(H_1)$ whenever $\ker(H_1^T) = \{0\}$ and $\ker(H_2) \neq \{0\}$ (so that for a minimum-weight $x \in \ker(H_1)$ and a vector $v \notin \operatorname{im}(H_2^T)$, the vector $x \otimes v$ on $Q_L$ is a nontrivial pure-$Z$ logical operator of weight $d(H_1)$). Replacing the Kronecker product by a quasi-cyclic lifted product $\operatorname{LP}_{XZ}(A, B)$ couples the decoupled blocks into longer cyclic classical codes; numerical simulations in Roffe et al. (2023, Section 4) demonstrate biased-noise BP+OSD thresholds approaching $50\%$ at pure dephasing on finite-rate families.

## Proof sketch

Because $Z$-errors commute with every $Z$-component of a stabilizer and anticommute only with its $X$-component, the pure-$Z$ syndrome map is $e_Z \mapsto H_X' e_Z^T$. By the block-diagonal form $H_X' = \operatorname{diag}(H_1 \otimes I_{n_2},\, H_1^T \otimes I_{m_2})$, the kernel splits as $\ker(H_X') = (\ker(H_1) \otimes \mathbb{F}_2^{n_2}) \oplus (\ker(H_1^T) \otimes \mathbb{F}_2^{m_2})$, whose minimum nonzero Hamming weight is $\min(d(H_1), d(H_1^T))$. Since every nontrivial pure-$Z$ logical operator is a nonzero element of $\ker(H_X')$, $d_Z \ge \min(d(H_1), d(H_1^T))$. Moreover, a linear combination $(u, v)$ of top and bottom checks has vanishing $X$-part iff $u \in \ker(H_1^T) \otimes \mathbb{F}_2^{n_2}$ and $v \in \ker(H_1) \otimes \mathbb{F}_2^{m_2}$, producing the exact pure-$Z$ stabilizer subgroup $\mathcal{S}_Z^{\mathrm{pure}} = (\ker(H_1) \otimes \operatorname{im}(H_2^T)) \oplus (\ker(H_1^T) \otimes \operatorname{im}(H_2))$. When $\ker(H_1^T) = \{0\}$ and $\ker(H_2) \neq \{0\}$, we have $\operatorname{im}(H_2^T) \subsetneq \mathbb{F}_2^{n_2}$, so choosing a standard basis vector $e_j \notin \operatorname{im}(H_2^T)$ and a minimum-weight vector $x \in \ker(H_1)$ yields a nontrivial pure-$Z$ logical operator $(x \otimes e_j, 0) \in \ker(H_X') \setminus \mathcal{S}_Z^{\mathrm{pure}}$ of weight $d(H_1)$, giving $d_Z = d(H_1)$.

## Depends on

- [Bias-tailored hypergraph-product and lifted-product quantum LDPC codes](bias-tailored-hypergraph-and-lifted-product-qldpc-codes.md)
- [One-dimensional decoupling of the $XZZX$ surface code under pure dephasing](xzzx-surface-code-one-dimensional-decoupling-under-pure-dephasing.md)

## Proof depends on

- [Bias-tailored hypergraph-product and lifted-product quantum LDPC codes](bias-tailored-hypergraph-and-lifted-product-qldpc-codes.md)
- [One-dimensional decoupling of the $XZZX$ surface code under pure dephasing](xzzx-surface-code-one-dimensional-decoupling-under-pure-dephasing.md)

## Sources

- J. Roffe, L. Z. Cohen, A. O. Quintavalle, D. Chandra and E. T. Campbell, *Bias-tailored quantum LDPC codes*, Quantum 7 (2023), 1005, Sections 3–4. [https://doi.org/10.22331/q-2023-05-15-1005](https://doi.org/10.22331/q-2023-05-15-1005)
