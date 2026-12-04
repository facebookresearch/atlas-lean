---
declaration: theorem
---

# Arbitrary corner phases give a bounded functional sum

For unit complex phases $\sigma_{ab}$ at level $n$, $\|\sum_{a,b\in D_n}\sigma_{ab}F_{a;b}\|\le1$.

## Proof sketch

At every $m\ge n$, the finite trace density changes the flat matrix entries only by conjugate unit phases. Every column still has norm one, so its projective matrix norm is at most $|D_m|$. Divide by that dimension in the trace formula and use the unit tail state. The ultrafilter ignores the finitely many earlier stages.

## Depends on

- [Mixed prefix-corner families](../tensor-certificate-construction/mixed-corner-families.md)

## Proof depends on

- [Flat entry magnitudes of the finite kernels](../tensor-certificate-construction/finite-kernel-entry-magnitude.md)
- [The column bound for the finite projective matrix norm](../matrix-and-hilbert-foundations/matrix-column-nuclear-bound.md)
- [Finite trace matrices paired with a tail functional](../matrix-and-hilbert-foundations/finite-trace-tail-functional.md)
- [Ultralimit functionals on the diagonal lift](../matrix-and-hilbert-foundations/ultralimit-diagonal-functional.md)

## Sources

- A. Szankowski, B(H) does not have the approximation property, Acta Mathematica 147 (1981), 89–108 — [source edition](https://doi.org/10.1007/BF02392870), Condition(ii),(5.1), full proof printed p104.
