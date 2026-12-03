# Yosida approximations converge to the minimal section

For every x∈D(A), A_λx→A^0x in H as λ decreases to zero, and ||A_λx|| increases to ||A^0x||.

## Proof sketch

The graph bound gives ||A_λx||≤||A^0x||. Norm order therefore gives a finite limiting squared norm. The two-parameter distance estimate makes A_λx a Cauchy family as λ→0, because the difference of its two squared norms tends to zero. Completeness of H gives a strong limit b. Meanwhile J_λx→x, and the bounded graph-closure lemma applied to (J_λx,A_λx) puts b in A(x). Its norm is at most ||A^0x||, so uniqueness of the minimal-norm element gives b=A^0x. This argument does not require separability or a weak sequential compactness theorem.

## Depends on

- [The minimal-norm section of a maximal monotone relation](minimal-norm-monotone-section.md)
- [Yosida approximation of a maximal monotone relation](nonlinear-yosida-approximation.md)

## Proof depends on

- [Resolvents converge to the identity on the closed domain](resolvent-identity-limit-and-graph-bound.md)
- [Norm order and distance bound for Yosida parameters](yosida-parameter-norm-order.md)
- [Bounded strong-weak limits stay in a maximal monotone graph](../graphs-and-maximality/bounded-strong-weak-graph-closedness.md)

## Sources

- Patrick L. Combettes, Monotone operator theory in convex optimization, Mathematical Programming170(2018),177–206, DOI10.1007/s10107-018-1303-3 — [source edition](https://doi.org/10.1007/s10107-018-1303-3), The graph and resolvent characterizations(1.6),(1.8), printed p.179; the displayed complete Cauchy deduction supplies the minimal-section limit.
