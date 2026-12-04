# A shifted prime-power unit polynomial is Eisenstein

Let $A$ be a mixed-characteristic discrete valuation ring with fraction field $K$, residue characteristic a prime $p$ and uniformizer $\pi$. For $n\ge1$ and $m=p^n$, the polynomial $(X+1)^m-(1+\pi)$ is irreducible over $K$.

## Proof sketch

The polynomial is monic of degree $m$. Iterated Frobenius reduces it to $X^m$ in the residue field, so all lower coefficients belong to the maximal ideal. Its constant coefficient is $-\pi$, outside the square of that ideal: otherwise cancellation of $\pi$ would make it a unit. Monicity gives primitivity. Eisenstein proves irreducibility over $A$; the monic Gauss lemma transfers it to the fraction field, since a DVR is integrally closed.

## Depends on

- [Field](../../../../../Algebra/rings-and-fields/field.md)

## Proof depends on

- [Eisenstein's prime-ideal irreducibility criterion](eisenstein-prime-ideal-criterion.md)
- [Prime-power Frobenius is additive](iterated-frobenius-additivity.md)
- [Monic Gauss lemma over a normal base](monic-gauss-over-normal-base.md)

## Sources

- H. Bass, J. Milnor and J.-P. Serre, Solution of the congruence subgroup problem for SL_n (n≥3) and Sp_2n (n≥2), Publications Mathématiques de l’IHÉS 33(1967),59–137 — [checked source](https://www.numdam.org/item/PMIHES_1967__33__59_0.pdf), Derived shifted-Eisenstein construction for the h=1 case of(A.17), printed pp.86–87; no general wild-unit filtration statement is inferred.
