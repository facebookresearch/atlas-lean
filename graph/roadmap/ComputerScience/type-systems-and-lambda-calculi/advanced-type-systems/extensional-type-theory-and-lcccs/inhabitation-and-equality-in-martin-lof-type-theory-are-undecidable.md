# Type inhabitation and judgmental equality in Martin-Löf type theory are undecidable

Type inhabitation in Martin-Löf type theory with identity types, dependent function types and one base type is undecidable; with extensional identity types, judgmental equality is undecidable as well.

**Setting (Castellan, Clairambault and Dybjer).** Consider Martin-Löf type theory with a base type $o$, dependent function types $\Pi$ and identity types $\mathrm{I}(A, a, b)$, either *intensional* or *extensional*; with extensional identity types, an inhabitant of $\mathrm{I}(A, a, b)$ in a context $\Gamma$ forces the judgment $\Gamma \vdash a = b : A$. *Type inhabitation* asks, given a context $\Gamma$ and a type $A$ in it, whether some term $t$ has $\Gamma \vdash t : A$; *judgmental equality* asks, given $\Gamma \vdash a : A$ and $\Gamma \vdash b : A$, whether $\Gamma \vdash a = b : A$ is derivable.

**Theorem (Castellan, Clairambault and Dybjer).**

1. Type inhabitation in Martin-Löf type theory with intensional or extensional identity types, $\Pi$-types and a base type is undecidable.
2. Judgmental equality in Martin-Löf type theory with extensional identity types, $\Pi$-types and a base type is undecidable; this also holds when a unit type and $\Sigma$-types are added. In particular, judgmental equality of terms is undecidable in the [cwf-calculi](the-cwf-calculus-for-extensional-type-theory.md) $\mathcal T^{\mathrm I,\Pi}$ and $\mathcal T^{\mathrm I,\mathrm N_1,\Sigma,\Pi}$.
3. Judgmental equality in Martin-Löf type theory with extensional identity types, $\Pi$-types and a universe $U$ is undecidable.

## Depends on

- [The cwf-calculus for extensional type theory](the-cwf-calculus-for-extensional-type-theory.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Expansion

All clauses reduce from convertibility of closed terms of combinatory logic. For the base type $o$ of the signature, consider the context $\Gamma_{CL}$ declaring variables $k, s : o$, an application operation $\cdot : o \to o \to o$ and axioms $\mathit{ax}_k : \Pi x\, y : o.\ \mathrm{I}(o, k \cdot x \cdot y, x)$ and $\mathit{ax}_s : \Pi x\, y\, z : o.\ \mathrm{I}(o, s \cdot x \cdot y \cdot z, x \cdot z \cdot (y \cdot z))$. The type $\mathrm{I}(o, M, M')$ is inhabited in $\Gamma_{CL}$ exactly when the closed combinatory terms $M$ and $M'$ are convertible: convertibility can be derived inside the theory, and conversely a model interprets $o$ as the set of combinatory terms modulo convertibility. With extensional identity types this inhabitation is equivalent to the judgment $\Gamma_{CL} \vdash M = M' : o$, which gives clause 2. For clause 3, the context instead declares $X : U$ and the same variables and axioms with $X$ in place of $o$.

A good expansion has pages for: the undecidability of convertibility of closed combinatory terms built from $k$ and $s$, from a source that settles it; the same page would serve the [undecidability of subtyping in F-omega with type intervals](../higher-order-subtyping-with-type-intervals/subtyping-in-f-omega-with-intervals-undecidable.md), whose proof also starts from SK convertibility; the context $\Gamma_{CL}$ and each direction of the equivalence between inhabitation of $\mathrm I(o, M, M')$ and convertibility; for clause 2, the reduction in the cwf-calculi $\mathcal T^{\mathrm I,\Pi}$ and $\mathcal T^{\mathrm I,\mathrm N_1,\Sigma,\Pi}$; and, for clause 1 with intensional identity types and for clause 3, the presentations of Martin-Löf type theory concerned.

## Remarks

The source's claims beyond the statement above. "We are not aware of any published proof of this theorem, but see Hofmann [10] for a proof which instead uses the natural number type." (§2, p. 4, on clause 3; the source's reference [10] is M. Hofmann, *Extensional concepts in intensional type theory*, PhD thesis, University of Edinburgh, 1995) and "Note that we don't need any closure properties at all for U – only the ability to quantify over small types. Hence we prove a slightly stronger theorem than the folklore theorem which assumes that U is closed under function types" (§2, p. 5, on clause 3).

## Sources

- Simon Castellan, Pierre Clairambault and Peter Dybjer, *Undecidability of Equality in the Free Locally Cartesian Closed Category (Extended version)*, Logical Methods in Computer Science 13(4:22), 2017, https://doi.org/10.23638/LMCS-13(4:22)2017, read in the journal's typeset version (arXiv:1504.03995v3): §2, Theorems 2.1, 2.2 and 2.4 and the arguments after them (pp. 3–5), with the sentence after Theorem 2.2 that the theorem also holds with $\mathrm N_1$ and $\Sigma$-types added (p. 4), whose resulting fragment the source presents as $\mathcal T^{\mathrm I,\mathrm N_1,\Sigma,\Pi}$ (Theorem 4.25, p. 29), and §5 (undecidability of equality in $\mathcal T^{\mathrm I,\Pi}$, p. 29).
