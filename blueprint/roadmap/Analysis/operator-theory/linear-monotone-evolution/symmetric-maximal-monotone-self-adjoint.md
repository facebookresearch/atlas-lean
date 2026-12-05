# Symmetric maximal monotone operators are self-adjoint

A symmetric linear maximal monotone operator A on a real Hilbert space is self-adjoint,
with its original domain equal to the domain of its Hilbert adjoint.

## Proof sketch

Its everywhere-defined resolvent J=(I+A)^(-1) is bounded and symmetric, hence
self-adjoint. For u∈D(A*) put f=u+A*u. Testing against v=Jw shows (f,Jw)=(u,w) for every
w, and therefore u=Jf∈D(A). Symmetry already gives the reverse inclusion of domains.

## Depends on

- [Linear maximal monotone operators on Hilbert space](linear-maximal-monotone.md)
- [The adjoint of a partial linear map](../spectral-theory/partial-hilbert-operators/adjoint-of-a-partial-linear-map.md)

## Proof depends on

- [Closedness and dense domain of a linear maximal monotone operator](linear-maximal-monotone-closed-dense.md)
- [Contractive resolvents of a linear maximal monotone operator](linear-monotone-resolvent.md)

## Sources

- Haim Brézis, Functional Analysis, Sobolev Spaces and Partial Differential Equations, Universitext, Springer, 2011, DOI 10.1007/978-0-387-70914-7 — [checked edition](https://www.math.utoronto.ca/almut/Brezis.pdf), Proposition 7.6 and its full resolvent-domain proof, printed p.193.
