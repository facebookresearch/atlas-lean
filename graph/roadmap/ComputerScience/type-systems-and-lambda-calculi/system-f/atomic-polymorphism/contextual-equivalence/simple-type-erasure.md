# Atomic typing implies simple typing after type erasure

Fix one simple base type $o$. Erase a polymorphic type by $|X|=o$, $|A\to B|=|A|\to|B|$, and $|\forall X.\,A|=|A|$. For a finite term context $\Gamma$, keep its domain and put $|\Gamma|(x)=|\Gamma(x)|$.

If $\Gamma\vdash t:A$ is derivable in Curry-style atomic System F, then $|\Gamma|\vdash t:|A|$ is derivable in the simply typed lambda calculus. It is the **same** pure lambda term in both judgments: erasure here acts on its assigned types, not on its term syntax.

## Depends on

- [Typing in atomic System F](atomic-typing.md)
- [Simple type assignment à la Curry](../../../simply-typed-lambda-calculus/decision-problems-for-simple-types/simple-type-assignment-a-la-curry.md)

## Proof depends on

None beyond the two typing systems above; the source uses induction on the typing derivation.

## Sources

- P. Pistone and L. Tranchini, [“What’s Decidable About (Atomic) Polymorphism?”](https://doi.org/10.4230/LIPIcs.FSCD.2021.27), FSCD 2021, §4, Lemma 7, p. 27:8.
