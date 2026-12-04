# Haagerup dual forms and row factorization

For operator spaces $E\subseteq A,F\subseteq B$ in nonzero complex C*-algebras A,B, a
bilinear form $b(x,y)=\langle u(x),y\rangle$ has norm at most one on $E\otimes_hF$ if
and only if there are states $f$ on $A$ and $g$ on $B$ with $|b(x,y)|\le
f(xx^*)^{1/2}g(y^*y)^{1/2}$. Equivalently $u:E\to F^*$ factors completely boundedly
through a row Hilbert operator space with factorization cost at most one.

## Proof sketch

The row/column norm inequality is exactly the Haagerup norm dual estimate. The state
estimate follows from the source’s Hahn–Banach separation argument; the row
factorization is its GNS realization.

## Depends on

- [Haagerup operator-space tensor product](haagerup-tensor-product.md)
- [Dual operator spaces](operator-space-dual.md)
- [Row operator spaces](../matrix-norms-and-complete-boundedness/row-operator-space.md)
- [States on complex C*-algebras](../../../../gns-construction/cstar-state.md)

## Proof depends on

- [Hahn–Banach separation of an open convex set from a disjoint convex set](../../../../../banach-spaces/duality-and-weak-topologies/hahn-banach-theorem/hahn-banach-separation.md)
- [Extension of a state to the coefficient unitization](../../../../gns-construction/state-unitization.md)
- [GNS cyclic vector of a state](../../../../gns-construction/c-star-algebra-gns-cyclic-vector.md)

## Sources

- Gilles Pisier, Grothendieck’s Theorem, past and present, Bulletin of the AMS 49 (2012), 237–323, DOI 10.1090/S0273-0979-2011-01348-9; arXiv:1101.4195 1101.4195v3 fixed author version — [checked edition](https://arxiv.org/pdf/1101.4195v3), Theorem 14.1 and proof; Remark 13.11, author pp. 46–48.
