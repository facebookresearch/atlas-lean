---
declaration: theorem
---

# The early-stage corner normal form

For $m\le n$, the grouped stage operator has norm $Q_n^{-1}\|P_SV_\star^{(n)}P_A\|_{\mathrm{op}}$, and the row refinement has the same value.

## Proof sketch

At $m=n$, use $U_{n,n+1}=U_{n,n}\otimes Y_{n+1}$; at $m<n$, use the remaining current factor $Y_n$. Fixed coordinates give phases and the scalar $Q_n^{-1}$. The deleted-child tail is a unitary times $I-P_g$, with nonzero range because $|K_{n+1}|>1$. Apply the block-amplification norm identity, including the outer Hilbert tail.

## Depends on

- [Finite matrices representing the grouped sums](grouped-finite-corner-matrices.md)

## Proof depends on

- [The finite stage kernels O and U](../tensor-certificate-construction/finite-stage-kernels.md)
- [Strict matrix equivalence preserves the two norms](../matrix-and-hilbert-foundations/strict-matrix-equivalence.md)
- [Norm of orthogonal Hilbert block amplifications](orthogonal-tail-block-norms.md)

## Sources

- A. Szankowski, B(H) does not have the approximation property, Acta Mathematica 147 (1981), 89–108 — [source edition](https://doi.org/10.1007/BF02392870), Cases2–3,(4.4), printed p102.
