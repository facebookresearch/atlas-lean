# Triorthogonal matrices and Bravyi–Haah magic-state distillation codes

A binary matrix $G \in \mathbb{F}_2^{m \times n}$ is triorthogonal if every pair and every triple of distinct rows of $G$ have even overlap; its even-weight rows define a CSS code on which $T^{\otimes n}$ followed by a physical Clifford correction implements logical $T$, yielding the Bravyi–Haah $[[3k + 8, k, 2]]$ family whose distillation exponent $\gamma = \log_2(3 + 8/k)$ approaches $\log_2 3 \approx 1.585$ from above as $k \to \infty$.

Let $G \in \mathbb{F}_2^{m \times n}$ be a binary matrix with rows $g_1, \dots, g_m \in \mathbb{F}_2^n$, partitioned into $k$ odd-weight rows $G_1$ and $m - k$ even-weight rows $G_0$.

**(1) Triorthogonality condition and transversal $T$ gate.** (Bravyi–Haah 2012, Section III) Call $G$ *triorthogonal* if for *all* pairs of distinct rows $a \neq b$ and *all* triples of distinct rows $a < b < c$ in $G$,

$$
|g_a \wedge g_b| \equiv 0 \pmod{2}, \qquad |g_a \wedge g_b \wedge g_c| \equiv 0 \pmod{2},
$$

where $\wedge$ denotes bitwise AND and $|\cdot|$ denotes Hamming weight. Taking the rows of $G_0$ as $X$-stabilizers and the orthogonal complement $G^\perp$ as $Z$-stabilizers yields a CSS code $[[n, k, d]]$ for which there is a physical Clifford unitary $U$, built from controlled-$Z$ ($\Lambda(Z)$) and $S$ gates, such that $U \cdot T^{\otimes n}$ preserves the code space and implements the logical $T$ gate on every logical qubit (Bravyi–Haah 2012, Lemma 2, Section IV). The [transversal gate](../fault-tolerant-gates/transversal-gate.md) $T^{\otimes n}$ alone need not preserve the code space.

**(2) Bravyi–Haah $[[3k + 8, k, 2]]$ distillation family.** (Bravyi–Haah 2012, Section IV) For every even integer $k \ge 2$, there exists an explicit triorthogonal matrix yielding a $[[3k + 8, k, 2]]$ CSS code that distills $k$ magic states $|T\rangle = T H |0\rangle$ (the state called $|A\rangle$ on the [magic-state](../fault-tolerant-gates/magic-state.md) page) from $3k + 8$ noisy inputs of error $\varepsilon$ with leading output error $(3k + 1)\varepsilon^2 + O(\varepsilon^3)$ and asymptotic distillation scaling exponent

$$
\gamma_k = \log_2\!\left(\frac{3k + 8}{k}\right) = \log_2\!\left(3 + \frac{8}{k}\right) \xrightarrow{k \to \infty} \log_2 3 \approx 1.585
$$

approaching $\log_2 3$ from above (improving on the $[[15, 1, 3]]$ exponent $\log_3 15 \approx 2.465$).

## Proof sketch

For any basis state $|\mathbf{x}\rangle$ in the support of a logical codeword $|\bar{\mathbf{u}}\rangle = \sum_{\mathbf{v} \in \operatorname{row}(G_0)} |\mathbf{u} G_1 \oplus \mathbf{v}\rangle$, expand the Hamming weight $|\mathbf{x}| = |\bigoplus_i a_i g_i| \pmod{8}$ using the inclusion-exclusion identity $|x \oplus y| = |x| + |y| - 2|x \wedge y|$ and $|x \oplus y \oplus z| = \sum |x| - 2\sum |x \wedge y| + 4|x \wedge y \wedge z|$. Because all triple overlaps $|g_a \wedge g_b \wedge g_c|$ are even, the $4|\cdot|$ terms vanish modulo $8$; pairwise orthogonality ensures the $2|\cdot|$ terms depend only on quadratic phases (which are Clifford operations), leaving only the diagonal $\pi/8$ phases on odd-weight rows of $G_1$ modulo $8$. For the $[[3k + 8, k, 2]]$ family, explicit Reed–Muller puncturing produces $k$ odd-weight rows and distance $2$, giving output error $(3k+1)\varepsilon^2 + O(\varepsilon^3)$ and exponent $\log_2((3k+8)/k)$.

## Depends on

- [Distance of a CSS code](../css-codes/distance-of-a-css-code.md)
- [Magic states](../fault-tolerant-gates/magic-state.md)
- [Transversal gate](../fault-tolerant-gates/transversal-gate.md)
- [The fifteen-qubit quantum Reed–Muller code](../small-stabilizer-codes/fifteen-qubit-quantum-reed-muller-code.md)

## Proof depends on

- [Transversal $T$ preserves the fifteen-qubit code](../small-stabilizer-codes/transversal-t-preserves-the-fifteen-qubit-code.md)
- [Distance of a CSS code](../css-codes/distance-of-a-css-code.md)
- [Magic states](../fault-tolerant-gates/magic-state.md)
- [Transversal gate](../fault-tolerant-gates/transversal-gate.md)

## Sources

- S. Bravyi and J. Haah, *Magic-state distillation with low overhead*, Phys. Rev. A 86 (2012), 052329, Sections III and IV. <https://doi.org/10.1103/PhysRevA.86.052329>
