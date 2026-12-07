# One-dimensional decoupling of the $XZZX$ surface code under pure dephasing

Under pure $Z$-noise (or pure $X$-noise), every bulk single-qubit error on the $XZZX$ surface code excites only two aligned checks, decoupling the code into 1D repetition chains: $d_x$ parallel length-$d_z$ chains on the unrotated patch, one length-$d$ diagonal on the rotated patch, or $\gcd(L_x, L_z)$ cycles on the torus.

Consider the $XZZX$ surface code under pure $Z$-noise ($p_X = p_Y = 0$) in each of its three standard geometries.

**(Theorem, Bonilla Ataides et al. 2021, Results).**

**(1) Exact 1D syndrome confinement.** On the periodic rotated torus $\Lambda_{L_x, L_z}$ with $S_{r, c} = X_{r, c} Z_{r, c+1} Z_{r+1, c} X_{r+1, c+1}$, a single-qubit $Z$-error $Z_{r, c}$ anticommutes *exclusively* with the two plaquettes $S_{r, c}$ and $S_{r-1, c-1}$ along the diagonal $r - c = \text{const}$, while $X_{r, c}$ anticommutes exclusively with $S_{r, c-1}$ and $S_{r-1, c}$ along the orthogonal anti-diagonal $r + c = \text{const}$. On the unrotated $d_x \times d_z$ open patch, these two orthogonal axes align directly with the horizontal rows ($Z$-errors) and vertical columns ($X$-errors).

**(2) Exact 1D decoupling across geometries.** Under pure $Z$-noise:

- *Periodic rotated torus $L_x \times L_z$ ($L_x, L_z \ge 3$):* The $Z$-error parity-check matrix splits into $g := \gcd(L_x, L_z)$ disjoint periodic 1D repetition cycles of length $\ell := \operatorname{lcm}(L_x, L_z) = L_x L_z / g$. In particular, when $\gcd(L_x, L_z) = 1$ (e.g. $L_z = L_x + 1$), the entire $L_x L_z$-qubit torus forms a single closed 1D cycle of length $L_x L_z$, encoding $k = 1$ logical qubit with pure-$Z$ distance $d_Z = L_x L_z$.
- *Open unrotated ($45^\circ$-oriented) $d_x \times d_z$ patch ($n = d_x d_z + (d_x - 1)(d_z - 1)$ qubits):* Pure $Z$-errors decouple into $d_x$ parallel horizontal 1D repetition chains of length $d_z$ (on the $H(r, \cdot)$ rows, each terminating on open rough boundaries so each row string $\prod_{c=0}^{d_z-1} Z_{H(r,c)}$ is a representative of logical $\bar{Z}$, giving $d_Z = d_z$) together with $d_x - 1$ horizontal chains of length $d_z - 1$ on the $V(r, \cdot)$ rows whose endpoints are bounded by weight-three smooth-boundary checks and therefore host no nontrivial pure-$Z$ logical operator.
- *Open rotated $d \times d$ square patch ($n = d^2$ qubits):* Pure $Z$-errors decouple into $2d - 1$ diagonal 1D chains of lengths $1, 2, \dots, d, \dots, 2, 1$; only the main diagonal of length $d$ terminates on open rough boundaries at both ends and carries the unique pure-$Z$ logical representative, while all shorter off-diagonal chains terminate on boundary checks and carry no logical operator.

## Proof sketch

In each geometry, every bulk qubit carries $X$ in exactly two stabilizers aligned along a single 1D axis ($r - c = \text{const}$ on the rotated lattice; horizontal rows on the unrotated patch), so the Tanner graph restricted to $Z$-errors has maximum degree $2$ and decomposes into disjoint 1D cycles or paths. On $\mathbb{Z}_{L_x} \times \mathbb{Z}_{L_z}$, the subgroup $\langle (1, 1) \rangle$ has order $\operatorname{lcm}(L_x, L_z)$ and index $\gcd(L_x, L_z)$; when $\gcd(L_x, L_z) = 1$, at least one of $L_x, L_z$ is odd, leaving the single global stabilizer relation $\prod_{r,c} S_{r,c} = I$ and $k = 1$. On the unrotated $d_x \times d_z$ patch, the $d_x$ rows $H(r, \cdot)$ each have $d_z$ qubits and $d_z - 1$ internal consecutive-pair $X$-checks (1D kernel spanned by the all-$Z$ row), while each $V(r, \cdot)$ row has $d_z - 1$ qubits and $d_z$ checks including both boundary endpoints (trivial kernel). On the rotated $d \times d$ patch, only the main diagonal meets open boundaries at both ends.

## Depends on

- [$XZZX$ surface code](xzzx-surface-code.md)
- [Phase-flip repetition code under biased Pauli noise](phase-flip-repetition-code-under-biased-noise.md)

## Proof depends on

- [$XZZX$ surface code](xzzx-surface-code.md)
- [Phase-flip repetition code under biased Pauli noise](phase-flip-repetition-code-under-biased-noise.md)

## Sources

- J. P. Bonilla Ataides, D. K. Tuckett, S. D. Bartlett, S. T. Flammia and B. J. Brown, *The XZZX surface code*, Nat. Commun. 12 (2021), 2172, Results and Methods. [https://doi.org/10.1038/s41467-021-22274-1](https://doi.org/10.1038/s41467-021-22274-1)
