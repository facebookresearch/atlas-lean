---
declaration: theorem
---

# Finite trace matrices paired with a tail functional

For a complex Hilbert space $E$, a finite $d\times d$ matrix $A$, and $\tau\in B(E)^*$, define on $B(E^d)$, with the Hilbert sum norm, $\Lambda_{A,\tau}(S)=\sum_{a,b}\overline{A_{ab}}\tau(S_{ab})$. This is a bounded complex-linear functional and $\|\Lambda_{A,\tau}\|\le\nu(A)\|\tau\|$.

## Proof sketch

For $A=uv^*$, the displayed value is $\tau$ applied to the row-column coefficient of $S$ between the finite Hilbert vectors $u,v$. Cauchy–Schwarz bounds the row map by $\|u\|$ and the column map by $\|v\|$. Expand any finite presentation of $A$, sum the resulting costs, and take their infimum. The formula is on the full bounded-operator space.

## Depends on

- [Finite Hilbert projective matrix norm](finite-hilbert-projective-matrix-norm.md)
- [Finite prefix and tail Hilbert decompositions](prefix-tail-hilbert-decomposition.md)

## Proof depends on

- [The column bound for the finite projective matrix norm](matrix-column-nuclear-bound.md)
- [Cauchy–Schwarz inequality in an inner product space](../../../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)

## Sources

- A. Szankowski, B(H) does not have the approximation property, Acta Mathematica 147 (1981), 89–108 — [source edition](https://doi.org/10.1007/BF02392870), Definition of phi^m and matrix/tail dual identification, printed p96.
