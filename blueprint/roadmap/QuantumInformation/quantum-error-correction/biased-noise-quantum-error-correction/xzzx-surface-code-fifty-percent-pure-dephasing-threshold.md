# Exact $50\%$ pure-dephasing threshold of the $XZZX$ surface code

Under i.i.d. pure $Z$-noise (or pure $X$-noise) of rate $p \in (0, 1/2]$, the $XZZX$ surface code achieves the exact code-capacity threshold $p_c = 1/2$ under efficient decoupled 1D minimum-weight matching decoding across unrotated rectangular, rotated square, and coprime periodic geometries.

Consider a family of $XZZX$ surface codes under i.i.d. pure $Z$-noise ($p_X = p_Y = 0$, $p_Z = p \in (0, 1/2]$).

**(Theorem, Bonilla Ataides et al. 2021, Results).** Under efficient 1D minimum-weight perfect matching (majority-vote) decoding along each decoupled 1D pure-$Z$ chain:

**(1) Exponential suppression for every $p \in (0, 1/2)$.** Let $p_{\mathrm{rep}}(\ell) = \sum_{k > \ell/2} \binom{\ell}{k} p^k (1 - p)^{\ell - k} \le (4 p(1 - p))^{\ell / 2}$ denote the majority-vote failure probability of a length-$\ell$ 1D repetition chain (for odd $\ell$). Then for every $p \in (0, 1/2)$:

- *Coprime periodic torus $L \times (L + 1)$* (single closed cycle of length $N = L(L + 1)$): $p_L(L) \le \bigl(4 p(1 - p)\bigr)^{L(L+1)/2} \to 0$ as $L \to \infty$.
- *Rotated $d \times d$ open square patch* (odd $d$, single main-diagonal logical chain of length $d$):

$$
p_L^{\mathrm{rot}}(d) = p_{\mathrm{rep}}(d) \le \bigl(4 p(1 - p)\bigr)^{d / 2} \xrightarrow[d \to \infty]{} 0.
$$

- *Unrotated ($45^\circ$-oriented) $d_x \times d_z$ open patch* (odd $d_z$, $d_x$ parallel logical chains of length $d_z$): because any single row represents logical $\bar{Z}$ and pairs of rows differ by products of stabilizers, a logical $\bar{Z}$ error occurs iff an odd number of the $d_x$ independent chains fail, giving

$$
p_L^{\mathrm{unrot}}(d_x, d_z) = \frac{1 - \bigl(1 - 2 p_{\mathrm{rep}}(d_z)\bigr)^{d_x}}{2} \le d_x \bigl(4 p(1 - p)\bigr)^{d_z / 2} \xrightarrow[d_z \to \infty]{} 0
$$

whenever $d_x = o\bigl((4 p(1 - p))^{-d_z / 2}\bigr)$ (in particular, for every polynomial aspect ratio $d_x = \operatorname{poly}(d_z)$, including square $d \times d$ unrotated patches).

**(2) Exact $50\%$ code-capacity threshold.** At $p = 1/2$, every error pattern is equiprobable and $p_L = 1/2$ for every lattice size. Since $p_L \to 0$ for every $p < 1/2$ and fails to vanish at $p = 1/2$, the exact pure-$Z$ (and by $90^\circ$ rotation, pure-$X$) code-capacity threshold is $p_c = 1/2$, saturating the quantum hashing bound.

## Proof sketch

By 1D decoupling of the $XZZX$ code under pure $Z$-noise, maximum-likelihood decoding decomposes into independent 1D majority-vote decodings on each chain. On the rotated $d \times d$ patch, every off-diagonal chain is uniquely decodable to zero logical error (its endpoints meet boundary checks), so logical failure occurs iff the single main diagonal of length $d$ fails, giving $p_L = p_{\mathrm{rep}}(d)$. On the unrotated $d_x \times d_z$ patch, the $d_x - 1$ smooth-boundary $V$-chains carry no logical error, while each of the $d_x$ independent $H$-chains of length $d_z$ contributes an independent factor of $\bar{Z}$ with probability $p_{\mathrm{rep}}(d_z)$; since $\bar{Z}^2 = I$, a net logical $\bar{Z}$ error occurs iff an odd number of the $d_x$ chains fail, giving $\frac{1 - (1 - 2 p_{\mathrm{rep}}(d_z))^{d_x}}{2} \le d_x p_{\mathrm{rep}}(d_z) \le d_x (4p(1-p))^{d_z / 2} \to 0$ for all $p \in (0, 1/2)$.

## Depends on

- [One-dimensional decoupling of the $XZZX$ surface code under pure dephasing](xzzx-surface-code-one-dimensional-decoupling-under-pure-dephasing.md)
- [Logical error rate, bit-flip floor, and optimal distance of the repetition-cat code](logical-error-rate-and-bit-flip-floor-of-repetition-cat-code.md)

## Proof depends on

- [One-dimensional decoupling of the $XZZX$ surface code under pure dephasing](xzzx-surface-code-one-dimensional-decoupling-under-pure-dephasing.md)
- [Logical error rate, bit-flip floor, and optimal distance of the repetition-cat code](logical-error-rate-and-bit-flip-floor-of-repetition-cat-code.md)

## Sources

- J. P. Bonilla Ataides, D. K. Tuckett, S. D. Bartlett, S. T. Flammia and B. J. Brown, *The XZZX surface code*, Nat. Commun. 12 (2021), 2172, Results. [https://doi.org/10.1038/s41467-021-22274-1](https://doi.org/10.1038/s41467-021-22274-1)
