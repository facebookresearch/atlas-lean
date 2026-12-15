# Undecidability of representation by subspace arrangements of unbounded scale

Fix a field $F$. There is no algorithm that, given the rank function $r$ of a finite matroid on $E$, decides whether it has a $c$-arrangement representation over $F$ for **some** integer $c\ge 1$. Such a representation consists of $c$-dimensional subspaces $A_e$ of an $F$-vector space satisfying

$$
\dim_F\!\left(\sum_{e\in X} A_e\right)=c\,r(X)\qquad(X\subseteq E).
$$

The conclusion holds for every fixed $F$. It also holds if one asks for a representation over some field, or over some member of a prescribed nonempty set of fields. In each version only the matroid is input; the scale is not fixed in advance (Problem 1.2 and Theorem 1.3).

The proof uses Slobodskoi's uniform word problem for finite groups: given a finite presentation and a word, does every homomorphism to a finite group kill the word? Theorem 9.1 computes a finite family of matroids for which a representable member exists exactly when the answer is **no**. Testing all members would therefore decide the word problem.

## Remarks

The theorem uses the strict $c$-arrangement convention of Definitions 3.1 and 3.5(a). For a loopless matroid this agrees with [multilinearity](multilinear-matroids.md); a loop would require a zero-dimensional subspace, not a $c$-dimensional one. Over an algebraically closed field and for each *fixed* $c$, Gröbner basis computations do decide representability. For $c=1$ over the rationals, §1.2 instead relates representability to Hilbert's tenth problem over the rationals. The same section applies Theorem 1.3 and Proposition 18 of El Rouayheb, Sprintson and Georghiades to obtain undecidability of the existence of a linear vector solution to a network coding instance.

## Depends on

- [Matroids](matroids-given-by-rank-functions.md)
- [Multilinear matroids](multilinear-matroids.md)
- [Has CArrangement Representation](has-carrangement-representation.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Field](../../../Algebra/rings-and-fields/field.md)

## Proof depends on

- [Reducing a finite-quotient word problem to a finite family of matroids](finite-family-reduction-to-matroids.md)
- [A finitely presented group in which triviality in all finite quotients is undecidable](../../../GroupTheory/profinite-and-topological-groups/triviality-problem-for-profinite-completions/triviality-in-finite-quotients-undecidable.md)

## Sources

- L. Kühne and G. Yashfe, “Representability of matroids by $c$-arrangements is undecidable”, *Israel Journal of Mathematics* 252 (2022), 95–147, [doi:10.1007/s11856-022-2345-z](https://doi.org/10.1007/s11856-022-2345-z). In [arXiv:1912.06123v2](https://arxiv.org/abs/1912.06123v2): Definition 1.1, Problem 1.2 and Theorem 1.3 (input and field quantifiers); Definitions 3.1, 3.3(b) and 3.5(a) (subspace convention); §1.3 and Theorem 1.4 (Slobodskoi); Theorem 9.1 and the conclusion of §9 (reduction); §1.2, first two paragraphs (network coding and the fixed-scale comparisons). (not read; unverified)
