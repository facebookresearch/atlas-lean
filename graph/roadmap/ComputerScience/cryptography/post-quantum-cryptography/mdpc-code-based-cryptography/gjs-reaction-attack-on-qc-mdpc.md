# Guo–Johansson–Stankovski (GJS) reaction key-recovery attack on QC-MDPC

Given decryption-failure oracle access to a static QC-MDPC secret key $(h_0, h_1)$ with non-negligible DFR, the Guo–Johansson–Stankovski reaction attack correlates decoding failures with cyclic distances in the error pattern to reconstruct the exact distance spectrum of $h_0$ and recover the secret key.

Let $(h_0, h_1) \in \mathcal{R}^2$ ($\mathcal{R} = \mathbb{F}_2[X]/(X^r - 1)$) be a static QC-MDPC secret key of weight $d$ per block. For any $h_0 \in \mathcal{R}$ with support $S(h_0) \subseteq \mathbb{Z}/r\mathbb{Z}$, define its **cyclic distance spectrum**

$$
D(h_0) = \left\{\min\bigl((i - j) \bmod r,\; (j - i) \bmod r\bigr) : i, j \in S(h_0),\; i \neq j\right\} \subseteq \{1, \dots, \lfloor r/2 \rfloor\}.
$$

Suppose an adversary can query a decryption oracle on ciphertexts with chosen weight-$t$ error patterns $(e_0, e_1)$ and observe whether decoding succeeds or fails (a **reaction attack**).

1. **Distance-spectrum bias (Guo–Johansson–Stankovski):** When $e_0$ contains pairs of ones at cyclic distance $\delta \in \{1, \dots, \lfloor r/2 \rfloor\}$, cancellations in the syndrome $s = e_0 h_0 + e_1 h_1$ occur with strictly higher probability if $\delta \in D(h_0)$ than if $\delta \notin D(h_0)$, lowering the conditional decoding failure probability $\Pr[\text{fail} \mid \delta \in D(e_0)]$ whenever $\delta \in D(h_0)$ (and further separating multiplicities of $\delta$).
2. **Full key recovery:** By querying $O(\mathrm{DFR}^{-1} \cdot r \log r)$ specially structured error vectors (e.g., $\psi$-patterns with pairs at fixed distance $\delta$), the adversary identifies $D(h_0)$ with overwhelming probability and then reconstructs $S(h_0)$ up to cyclic shift in polynomial time via a backtracking/clique algorithm, recovering the full secret key $(h_0, h_1)$ (since $h_1 = h h_0$).

This establishes that IND-CCA security of QC-MDPC schemes with static keys requires either ephemeral keys or a cryptographically negligible $\mathrm{DFR} \le 2^{-\lambda}$.

## Depends on

- [QC-MDPC McEliece and BIKE key encapsulation mechanism](qc-mdpc-mceliece-and-bike-kem.md)
- [Bit-flipping decoding and decoding failure rate bounds for QC-MDPC codes](bit-flipping-decoding-failure-rate-mdpc.md)

## Proof depends on

- [Bit-flipping decoding and decoding failure rate bounds for QC-MDPC codes](bit-flipping-decoding-failure-rate-mdpc.md)

## Expansion

Break down into: (1) exact syndrome-weight reduction when $e_0$ and $h_0$ share a cyclic distance $\delta$; (2) statistical gap between $\Pr[\text{fail} \mid \delta \in D(h_0)]$ and $\Pr[\text{fail} \mid \delta \notin D(h_0)]$ giving query complexity $O(\mathrm{DFR}^{-1} r \log r)$; (3) unique reconstruction of $S(h_0)$ up to cyclic shift and reflection from its distance spectrum $D(h_0)$ for random sparse subsets of $\mathbb{Z}/r\mathbb{Z}$.

## Sources

- Q. Guo, T. Johansson, and P. Stankovski, "A key recovery attack on MDPC with CCA security using decoding errors", in *ASIACRYPT 2016*, Lecture Notes in Computer Science 10031, Springer, 2016, pp. 789–815, [doi:10.1007/978-3-662-53887-6_29](https://doi.org/10.1007/978-3-662-53887-6_29), Sections 3–5.
