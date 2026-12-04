---
declaration: def
---

# The cylinder-function Hilbert space

For $n\ge0$, let $\mathscr C_{>n}$ be the complex cylinder functions on $\prod_{k>n}K_k$. For functions depending through $t$, set $\langle f,g\rangle=|D_{n,t}|^{-1}\sum_{a\in D_{n,t}}\overline{f(a)}g(a)$, where $D_{n,t}=\prod_{k=n+1}^tK_k$. These compatible genuine inner products define the separable Hilbert completion $H_{>n}$, with unit vector $1$; write $H_0=H_{>0}$.

## Construction

Adding a coordinate preserves the uniform average. Every nonzero cylinder function has positive squared norm, since each finite atom has positive weight. Complete this inner-product space. Rational-complex-valued cylinder functions form a countable dense set. The constant one function has norm one before and after completion. This construction uses the cylinder completion itself.

## Depends on

- [A concrete Szankowski parameter sequence](../hadamard-and-partition-data/szankowski-parameter-sequence.md)
- [Real and complex Hilbert spaces](../../../../../hilbert-spaces/hilbert-space.md)

## Sources

- A. Szankowski, B(H) does not have the approximation property, Acta Mathematica 147 (1981), 89–108 — [source edition](https://doi.org/10.1007/BF02392870), Product probability/Hilbert model, printed pp93–94.
- The mathlib community, Mathlib at fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/Completion.lean), UniformSpace.Completion inner-product-space construction.
