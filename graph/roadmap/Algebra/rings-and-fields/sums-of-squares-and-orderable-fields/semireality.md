# Semireality as a condition on one plus a sum of squares

Let $R$ have addition, multiplication and distinguished elements $0$ and $1$. It is *semireal* if $1+s\ne0$ for each sum of squares $s$ in $R$. Neither additive inverses nor any ring laws are required to state this condition.

## Sources

- Christoph Schwarzweller, [*Formally Real Fields*](https://mizar.uwb.edu.pl/fm/2017-25/pdf25-4/realalg2.pdf), *Formalized Mathematics* 25 (2017), 249–259, §4, Definition 3, p. 252: in a ring the source calls exclusion of $-1$ from the sums of squares formal reality. The pinned predicate uses $1+s\ne0$, so it can be stated without subtraction.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsSemireal](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Ring/Semireal/Defs.lean#L38 "IsSemireal").
