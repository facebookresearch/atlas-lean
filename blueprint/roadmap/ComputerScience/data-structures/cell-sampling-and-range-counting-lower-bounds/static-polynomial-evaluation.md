# Static polynomial evaluation problem

For a finite field $\mathbb{F}$ with decidable equality and $n \ge 1$, the *polynomial evaluation problem* is the function $f : \mathbb{F}^{n+1} \times \mathbb{F} \to \mathbb{F}$ that takes as input a polynomial $P \in \mathbb{F}[X]$ of degree at most $n$, given by its coefficients $a_0,\ldots,a_n$ from the constant term upward, and answers queries $x \in \mathbb{F}$ with $f(a,x)=P(x)=\sum_{i=0}^{n}a_i x^i$. Leading zero coefficients and the zero polynomial are permitted.

## Expansion

Statement prerequisites:

- [Static cell-probe structure with space $S$ and query time $t$](static-cell-probe-structure.md)

## Sources

- Kasper Green Larsen, "Higher Cell Probe Lower Bounds for Evaluating Polynomials", FOCS (2012).
