---
declaration: theorem
---

# Strict matrix equivalence preserves the two norms

Row and column permutations, multiplication of rows and columns by unit complex phases, transposition, and insertion or deletion of wholly zero rows or columns preserve both $\|\cdot\|_{\mathrm{op}}$ and $\nu$.

## Proof sketch

Permutations and phases preserve Euclidean vector norms and presentation costs. Transposition sends $uv^*$ to $\overline v \overline u^{ *}$. For operator norms, use the finite bilinear description $\|A\|_{\mathrm{op}}=\sup_{\|u\|,\|v\|\le1}|u^*Av|$, proved by Cauchy–Schwarz and normalization of a nonzero $Av$; conjugating and exchanging $u,v$ handles transposition. Zero extension and coordinate restriction are inverse on the supported coordinates and are contractions. Apply every transformation and its inverse.

## Depends on

- [Finite Hilbert projective matrix norm](finite-hilbert-projective-matrix-norm.md)

## Proof depends on

- [Cauchy–Schwarz inequality in an inner product space](../../../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)

## Sources

- A. Szankowski, B(H) does not have the approximation property, Acta Mathematica 147 (1981), 89–108 — [source edition](https://doi.org/10.1007/BF02392870), Strict equivalence definition, printed p93.
