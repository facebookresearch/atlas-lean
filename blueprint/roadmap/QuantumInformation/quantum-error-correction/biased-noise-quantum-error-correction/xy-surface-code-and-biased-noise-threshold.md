# $XY$ surface code and ultrahigh biased-noise threshold

Applying the uniform single-qubit Clifford deformation $\sqrt{X}$ (equivalently $HSH$, swapping $Y$ and $Z$) across all qubits of a rotated $d \times d$ CSS surface code yields the $XY$ surface code, where odd-$d$ patches achieve pure-$Z$ distance $d^2$ and a $50\%$ pure-dephasing code-capacity threshold.

Consider a $d \times d$ rotated planar CSS surface code ($d \ge 3$) with checkerboard $X$-type plaquette checks $A_p = \prod_{v \in p} X_v$ and $Z$-type plaquette checks $B_q = \prod_{v \in q} Z_v$ (weight $4$ in the bulk, weight $2$ on the boundaries). Apply the uniform single-qubit Clifford deformation $C = \bigotimes_v U_v$ where $U_v = H S H$ (a $\pi/2$ rotation about the $X$-axis, $\sqrt{X}$ up to phase), mapping $(X_v, Y_v, Z_v) \mapsto (X_v, Z_v, -Y_v)$ and transforming the $Z$-plaquettes into $Y$-plaquettes $B_q^{(Y)} = \prod_{v \in q} Y_v$ while leaving $A_p = \prod_{v \in p} X_v$ unchanged.

**(Theorem, Tuckett–Bartlett–Flammia 2018; Tuckett et al. 2019).**

**(1) Enhanced pure-$Z$ syndrome weight.** In the $XY$ surface code, every bulk single-qubit $Z_v$ error anticommutes with *all four* incident plaquette stabilizers (two $A_p$ checks and two $B_q^{(Y)}$ checks), rather than only two as in the standard CSS surface code.

**(2) Quadratic pure-$Z$ distance for odd rotated patches and $50\%$ pure-dephasing threshold.** On a rotated $d \times d$ planar $XY$ surface code with odd $d$, the unique nontrivial pure-$Z$ logical operator is the full product $\bar{Z}_{\mathrm{all}} = \prod_v Z_v$ over all $d^2$ data qubits (the image under $C$ of the CSS logical $\bar{Y}$ operator), giving pure-$Z$ distance $d_Z = d^2$ (Tuckett et al. 2019, Section II). Under i.i.d. pure $Z$-noise ($p_X = p_Y = 0$, $p_Z = p \in (0, 1/2)$), exact maximum-likelihood decoding achieves code-capacity threshold $p_c = 1/2$ (matching the hashing bound $1 - H_2(p) = 0$ at $p = 1/2$). Under approximate tensor-network maximum-likelihood decoding on rotated patches, Tuckett–Bartlett–Flammia (2018) report numerical thresholds of $28.2(2)\%$ at bias $\eta = 10$ and $43.7(1)\%$ at pure dephasing ($\eta = \infty$), closely tracking the hashing bound across the bias range.

## Proof sketch

Because $Z_v$ anticommutes with both $X_v$ and $Y_v$, a pure-$Z$ operator $E = \prod_{v \in F} Z_v$ commutes with every $A_p$ and $B_q^{(Y)}$ iff $F$ intersects every bulk weight-$4$ plaquette and every boundary weight-$2$ plaquette in an even number of vertices. On the rotated $d \times d$ planar patch with odd $d$, propagating the even-intersection constraint inward from the four boundaries forces $F = \emptyset$ or $F = \text{all } d^2 \text{ vertices}$ (whereas for even $d$, $\prod_v Z_v$ lies in $\langle \mathcal{S}_C, iI \rangle$). Thus for odd $d$ there is a unique nontrivial pure-$Z$ logical coset representative $\bar{Z}_{\mathrm{all}}$ of weight $d^2$, and the only pure-$Z$ stabilizer is $I$: maximum-likelihood decoding compares the single error $E$ against its complement $E \cdot \bar{Z}_{\mathrm{all}}$, choosing the lower-weight string and succeeding with probability $\to 1$ as $d \to \infty$ for every $p < 1/2$ by the law of large numbers.

## Depends on

- [Clifford-deformed stabilizer codes](clifford-deformed-stabilizer-codes.md)
- [Planar surface code](../topological-codes/planar-surface-code.md)
- [Toric code maximum-likelihood decoding and Nishimori statistical-mechanics mapping](../decoding-and-thresholds-for-surface-and-ldpc-codes/toric-code-maximum-likelihood-decoding-and-nishimori-mapping.md)

## Proof depends on

- [Clifford-deformed stabilizer codes](clifford-deformed-stabilizer-codes.md)
- [Parameters of the planar surface code](../topological-codes/planar-surface-code-parameters.md)

## Sources

- D. K. Tuckett, S. D. Bartlett and S. T. Flammia, *Ultrahigh Error Threshold for Surface Codes with Biased Noise*, Phys. Rev. Lett. 120 (2018), 050505, main text and Table I. [https://doi.org/10.1103/PhysRevLett.120.050505](https://doi.org/10.1103/PhysRevLett.120.050505)
- D. K. Tuckett, A. S. Darmawan, C. T. Chubb, S. Bravyi, S. D. Bartlett and S. T. Flammia, *Tailoring Surface Codes for Highly Biased Noise*, Phys. Rev. X 9 (2019), 041031, Sections II and IV. [https://doi.org/10.1103/PhysRevX.9.041031](https://doi.org/10.1103/PhysRevX.9.041031)
