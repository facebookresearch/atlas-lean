# Entropic matroid representability is undecidable

No algorithm takes the rank table of a finite matroid $M=(E,r)$, always halts, and answers yes exactly when $M$ is entropic. The witnesses to entropicity would be jointly distributed discrete random variables $(X_e)_{e\in E}$ and a single scalar $\lambda>0$ such that $r(A)=\lambda H((X_e)_{e\in A})$ for every $A\subseteq E$, where $H$ is joint entropy.

The reduction takes a finite presentation of a group and a marked generator to a computable finite family of rank-three matroids. At least one member is entropic exactly when the generator survives in some finite quotient. A decider for entropicity could be run on each member and its answers combined by disjunction, deciding Slobodskoi's uniform word problem for finite groups. The presented group itself need not be finite.

Linear representability over some field, in contrast, is decidable. [Multilinear representability](multilinear-representability-is-undecidable.md) and [skew-linear representability](skew-linear-representability-is-undecidable.md) are separate undecidable problems.

Kühne and Yashfe also derive the undecidability of deciding which connected monotone access structures admit an ideal secret sharing scheme, using the correspondence between entropic and secret sharing matroids. Another consequence is the [undecidability of conditional independence implication](../../../InformationTheory/information-inequalities/undecidability-of-information-inequalities/conditional-independence-implication-is-undecidable.md), also proved independently by Li. These consequences concern different inputs from the matroid rank table above.

## Depends on

- [Matroids](matroids-given-by-rank-functions.md)
- [Entropic matroids](entropic-matroids.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Finite quotients and entropic augmented Dowling geometries](finite-quotients-and-entropic-dowling-geometries.md)
- [Slobodskoi's finite-quotient word problem](../../../GroupTheory/profinite-and-topological-groups/triviality-problem-for-profinite-completions/triviality-in-finite-quotients-undecidable.md)

## Sources

- Lukas Kühne and Geva Yashfe, “On entropic and almost multilinear representability of matroids,” *Duke Mathematical Journal* 175 (2026), no. 8, 1363–1451, [doi:10.1215/00127094-2025-0047](https://doi.org/10.1215/00127094-2025-0047). In arXiv:2206.03465v3: Problem 1.1, Theorem 1.2 and the ensuing discussion of secret sharing; Definition 2.3; Theorem 2.9; [Theorem 7.3](https://arxiv.org/html/2206.03465v3#S7.Thmtheorem3); Corollary 1.6 and Theorem 8.5.
