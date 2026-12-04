---
declaration: def
---

# Finite Hilbert projective matrix norm

For a complex $r\times c$ matrix $A$, use the Euclidean operator norm $\|A\|_{\mathrm{op}}$ from $\mathbb C^c$ to $\mathbb C^r$. Define its finite Hilbert projective matrix norm by $\nu(A)=\inf\{\sum_j\|u_j\|_2\|v_j\|_2:A=\sum_j u_jv_j^*\}$, with finite presentations. Equivalently, the second tensor factor is the continuous dual of $\mathbb C^c$. This formula gives a genuine norm, including zero-dimensional matrix spaces.

## Construction

Columns give a finite presentation. Cauchy–Schwarz bounds the operator norm by every presentation cost, giving nondegeneracy. Concatenation gives the triangle inequality; scaling presentations in both directions gives absolute homogeneity. The empty presentation handles zero. The conjugation in $v_j^*$ fixes the complex-dual convention.

## Depends on

- [Projective tensor products of Banach spaces](../../../../tensor-products/banach-projective-tensor-product.md)
- [Bounded linear operators between normed spaces](../../../../../operator-theory/bounded-operators/norms-and-operator-topologies/bounded-linear-operator.md)

## Proof depends on

- [Cauchy–Schwarz inequality in an inner product space](../../../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)

## Sources

- A. Szankowski, B(H) does not have the approximation property, Acta Mathematica 147 (1981), 89–108 — [source edition](https://doi.org/10.1007/BF02392870), Matrix/tensor norm conventions, printed p93; column estimate(4.9), printed p103.
