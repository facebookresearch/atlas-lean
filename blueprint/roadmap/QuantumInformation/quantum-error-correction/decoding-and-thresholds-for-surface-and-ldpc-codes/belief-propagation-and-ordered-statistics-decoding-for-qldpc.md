# Belief propagation with ordered-statistics decoding (BP+OSD) for quantum LDPC codes

Belief propagation with ordered-statistics post-processing (BP+OSD) decodes general CSS quantum LDPC codes by running message-passing belief propagation on the parity-check Tanner graph to obtain per-qubit marginal error probabilities and, whenever BP does not converge to a valid syndrome due to degenerate trapping sets, inverting an information set ordered by those marginals.

Let $H \in \mathbb{F}_2^{m \times n}$ be a sparse parity-check matrix ($H_Z$ for $X$-errors or $H_X$ for $Z$-errors) of a CSS quantum LDPC code of blocklength $n$, let $p = (p_1, \dots, p_n) \in (0, 1/2)^n$ be prior bit-error probabilities, and let $\sigma \in \mathbb{F}_2^m$ be an observed syndrome.

**(1) Belief propagation stage.** Run iterative sum-product (or min-sum) message passing for up to $T_{\max} \ge 1$ rounds on the Tanner graph of $H$ to estimate the posterior log-likelihood ratios $\ell_j = \ln\bigl((1 - \hat{p}_j)/\hat{p}_j\bigr)$ and hard-decision vector $\hat{e}^{\mathrm{BP}} \in \mathbb{F}_2^n$. If $H \hat{e}^{\mathrm{BP}} = \sigma$, return $\hat{e}^{\mathrm{BP}}$.

**(2)** (*Ordered-statistics post-processing*, Panteleev–Kalachev 2021) Otherwise, sort the qubit indices $\{1, \dots, n\}$ in order of decreasing posterior error probability $\hat{p}_j$ (least reliable first), select by Gaussian elimination over $\mathbb{F}_2$ the first $r = \operatorname{rank}(H)$ linearly independent columns of $H$ forming an invertible submatrix $H_S$ (with complementary columns $T$), and compute the order-$0$ solution $\hat{e}_T = 0$, $\hat{e}_S = H_S^{-1} \sigma$ (or order-$w$ OSD-CS, searching low-weight vectors $\hat{e}_T$ of Hamming weight at most $w$ to minimize $\sum_j \hat{e}_j \ln((1 - p_j)/p_j)$ while preserving $H \hat{e} = \sigma$).

Because quantum LDPC codes have low-weight degenerate stabilizers ($H_X H_Z^T = 0$), pure BP frequently fails on symmetric split-belief configurations even at low error rates; OSD breaks degeneracy deterministically in $O(n^3)$ worst-case time while guaranteeing a valid syndrome-matching correction whenever $\sigma \in \operatorname{im}(H)$.

## Depends on

- [Quantum LDPC code families and asymptotically good quantum codes](../homological-quantum-ldpc-codes/quantum-ldpc-code-families-and-good-codes.md)
- [Error syndrome of a stabilizer code](../stabilizer-formalism/error-syndrome.md)

## Proof depends on

None.

## Sources

- P. Panteleev and G. Kalachev, *Degenerate quantum LDPC codes with good finite length performance*, Quantum 5 (2021), 585, Section 5. <https://doi.org/10.22331/q-2021-11-22-585>
- J. Roffe, D. R. White, S. Burton and E. Campbell, *Decoding across the quantum low-density parity-check code landscape*, Phys. Rev. Research 2 (2020), 043423, Section III. <https://doi.org/10.1103/PhysRevResearch.2.043423>
