# Compact resolvent is constant along a connected type (A) family

On a nonzero complex Banach space E: For a type (A) family on a connected open parameter domain, with a nonempty resolvent set at every parameter, compact resolvent holds at all parameters or at none. Compact resolvent means that the resolvent at a point of the resolvent set is a compact operator.

## Proof sketch

Choose any two parameters z,w, and choose independently lambda_z in rho(A(z)) and lambda_w in rho(A(w)); these need not be the same resolvent point. Because the operators have the same domain D, (lambda_w-A(w))R(lambda_z,A(z)) is defined on all of E. Its A(w)R(lambda_z,A(z)) term has closed graph: R(lambda_z,A(z)) is bounded into E and A(w) is closed. The bounded closed-graph theorem therefore makes the entire factor bounded. The exact factorization R(lambda_z,A(z))=R(lambda_w,A(w))[(lambda_w-A(w))R(lambda_z,A(z))] shows that compactness at w implies compactness at z. Interchange z,w for the converse. The resolvent identity identifies compactness at any two resolvent points for each fixed operator. The argument uses only the common domain, closedness and nonempty resolvent sets; it does not need holomorphy or connectedness.

## Depends on

- [Common-domain holomorphic families of type (A)](holomorphic-family-type-a.md)
- [Compact operators between topological vector spaces](../../../../compact-and-fredholm/compact-operators/compact-operator.md)
- [Resolvents of closed Banach-space operators](../../../../strongly-continuous-semigroups/analytic-semigroups/sectorial-resolvents/closed-banach-operator-resolvent.md)

## Proof depends on

- [Closed graph theorem for a linear map](../../../../bounded-operators/norms-and-operator-topologies/closed-graph-linear-map-continuous.md)
- [The first resolvent identity for a closed operator](../../../../strongly-continuous-semigroups/analytic-semigroups/sectorial-resolvents/first-closed-operator-resolvent-identity.md)

## Sources

- Tosio Kato, Perturbation Theory for Linear Operators, corrected printing of the second edition (1980), Classics in Mathematics reprint, Springer, 1995, ISBN 3-540-58661-X — [source edition](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/kato1.pdf), VII Theorem 2.4 and proof, p. 377.
