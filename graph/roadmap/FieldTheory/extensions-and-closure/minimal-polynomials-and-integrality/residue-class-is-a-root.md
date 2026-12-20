# The residue class of the variable is a root

Let $F$ be a field and $f\in F[X]$ irreducible. In the quotient ring $E=F[X]/(f)$, write $a$ for the residue class of $X$, and map coefficients from $F$ to $E$ by taking their constant classes. Then $f(a)=0$ in $E$.

## Remarks

The [evaluation identity](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/AdjoinRoot.lean#L254 "AdjoinRoot.eval₂_root") holds already in the quotient ring for a polynomial over a commutative ring. In the field case the [field structure on the quotient](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/AdjoinRoot.lean#L615 "AdjoinRoot.instField") requires irreducibility; its [distinguished element](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/AdjoinRoot.lean#L162 "AdjoinRoot.root") is the class of the variable.

## Sources

- Keith Conrad, [*Roots and Irreducibles*](https://kconrad.math.uconn.edu/blurbs/galoistheory/rootirred.pdf), PDF dated November 2, 2025, §2, proof of Theorem 2.1, p. 1, construction for an irreducible polynomial.
- Thomas W. Judson, *Abstract Algebra: Theory and Applications*, [the author’s field-theory chapter](https://github.com/twjudson/aata/blob/a2ee960cb1dd024b791bb745289beab69316e22f/src/fields.xml), revision `a2ee960cb1dd024b791bb745289beab69316e22f`, `fields-theorem-fundamental-of-field-theory`, proof, in particular the quotient by an irreducible polynomial and the image of its variable.
