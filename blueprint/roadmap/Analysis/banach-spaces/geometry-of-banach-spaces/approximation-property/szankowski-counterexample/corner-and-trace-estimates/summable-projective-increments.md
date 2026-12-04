---
declaration: theorem
---

# Summable projective increments of the certificate

For $n\ge2$, $\|\beta_n-\beta_{n+1}\|_\pi\le2q_n^{-1/32}$.

## Proof sketch

Sign averaging and the grouped norm bounds give cost $Q_n^{-4}q_{n+1}^{-2}q_n^{31/32}$ per group. Multiply by the exact group count and use $Q_n=Q_{n-1}q_n$; each refinement costs at most $q_n^{-1/32}$. Add the two refinements.

## Depends on

- [The finite tensor certificate family](../tensor-certificate-construction/tensor-certificate-family.md)

## Proof depends on

- [The two-sided telescoping refinement](../tensor-certificate-construction/two-sided-tensor-refinement.md)
- [Row-column sign averaging bounds a tensor block](row-column-sign-projective-bound.md)
- [Diagonal sign isometries for the grouped corner tensors](grouped-sign-isometries.md)
- [The grouped functional norm bound](grouped-functional-norm-bound.md)
- [The grouped operator norm bound](grouped-operator-norm-bound.md)
- [The exact number of boundary groups](increment-group-count.md)

## Sources

- A. Szankowski, B(H) does not have the approximation property, Acta Mathematica 147 (1981), 89–108 — [source edition](https://doi.org/10.1007/BF02392870), Equations(3.0)–(3.5), complete estimate printed pp97–103.
