# HyperPlonk: Plonk over the Boolean hypercube with linear-time prover

Consider a Plonkish constraint system: a fixed gate polynomial of degree $d$ applied row by row to the selector values and wire values of $n=2^{\mu}$ gates, with a constant number of selector values and of wire values per row, together with copy constraints requiring the wire values to be invariant under a fixed permutation of the wire positions. Over a finite field $\mathbb{F}$ of size superpolynomially larger than $n + d\mu$, indexing the gates by the Boolean hypercube $\{0,1\}^{\mu}$ and encoding the wire values as multilinear polynomials turns the gate constraint into a zero-check and the copy constraints into a hypercube product check, giving a public-coin polynomial IOP with soundness error $O((n + d\mu)/|\mathbb{F}|)$. Compiled with a binding multilinear polynomial commitment scheme with knowledge-sound batched evaluation openings, this yields a public-coin interactive argument of knowledge with $O(\mu)$ rounds whose prover runs in time $O(n)$ field operations plus the commitment cost, with no FFTs, and which supports custom gates of high degree $d$ with prover cost $O(nd\log^{2}d)$ field operations for the sum-check when the gate polynomial has low depth and can be evaluated in time $O(d)$. HyperPlonk, the zkSNARK, is its Fiat–Shamir non-interactive version; for this logarithmic number of rounds the source bases the Fiat–Shamir step on security results for multi-round special-sound protocols and multi-round oracle proofs, not on the constant-round compilation statement, and that step is not claimed here; similarly, achieving zero knowledge requires the separate masked-oracle and zero-knowledge sum-check compiler of Chen et al. (Appendix A, Theorem A.3 and Corollary A.4), which is not claimed for the unmasked PIOP here.

## Depends on

- [Polynomial interactive oracle proofs](polynomial-iop.md)
- [Interactive arguments](../zero-knowledge-and-sigma-protocols/zero-knowledge-and-arguments/interactive-arguments.md)
- [Knowledge soundness](../zero-knowledge-and-sigma-protocols/zero-knowledge-and-arguments/knowledge-soundness.md)
- [Polynomial commitment schemes](../zero-knowledge-and-sigma-protocols/zero-knowledge-and-arguments/polynomial-commitment-schemes.md)
- [Succinct arguments and SNARKs](../zero-knowledge-and-sigma-protocols/zero-knowledge-and-arguments/succinct-arguments-and-snarks.md)

## Proof depends on

- [Product check over the Boolean hypercube with an auxiliary multilinear tree](hypercube-product-check.md)
- [Zero-check reduction to sum-check via the equality polynomial](zerocheck-reduction.md)
- [Compiling polynomial IOPs with polynomial commitments into succinct arguments](piop-compilation.md)

## Sources

- Binyi Chen, Benedikt Bünz, Dan Boneh, Zhenfei Zhang, "HyperPlonk: Plonk with Linear-Time Prover and High-Degree Custom Gates", EUROCRYPT (2023), IACR ePrint 2022/1355 (Section 2.1, non-interactive arguments; Section 2.3 and Theorem 2.4, PIOP compilation and batching; Section 3.1, sum-check prover time $O(2^{\mu} d\log^{2}d)$ field operations for low-depth polynomials that can be evaluated in time $O(d)$; Theorem 4.1, soundness and complexity, for constant numbers of witnesses and selectors per constraint; Appendix A, Theorem A.3 and Corollary A.4, zero-knowledge compiler), read as the version dated January 9, 2023, https://eprint.iacr.org/2022/1355.pdf.
