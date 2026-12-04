---
declaration: def
---

# Countably many copies of the cylinder Hilbert space

Let $\mathcal H$ be the Hilbert completion of finitely supported $H_0$-valued sequences indexed by $m\ge1$, with $\|(x_m)\|^2=\sum_m\|x_m\|^2$. It is separable and infinite-dimensional. Each copy has an isometric inclusion $i_m$ and a contractive coordinate map $c_m$, with $c_mi_k=\delta_{mk}I$.

## Construction

The finite-sum inner product gives the completion. Coordinate extraction is bounded and extends into complete $H_0$; the inclusion identities hold on the dense subspace and hence everywhere. Finitely supported sequences from a countable dense subset of $H_0$ give separability. The copies of its unit vector are an infinite orthonormal family.

## Depends on

- [The cylinder-function Hilbert space](cylinder-hilbert-space.md)

## Sources

- A. Szankowski, B(H) does not have the approximation property, Acta Mathematica 147 (1981), 89–108 — [source edition](https://doi.org/10.1007/BF02392870), Countable Hilbert copy-sum mathcalH, printed p94.
- The mathlib community, Mathlib at fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/Completion.lean), Hilbert completion of a pre-inner-product direct sum.
