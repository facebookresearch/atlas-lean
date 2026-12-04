# An arithmetic overring is a localization

Let $E$ be a number field, $A=\mathcal O_E$, and $A\subseteq B\subseteq E$ a unital overring. Put $S=\{s\in A\setminus\{0\}:s\text{ is a unit in }B\}$. Then $B$ is a localization of $A$ at $S$.

## Proof sketch

For $0\ne x\in B$, take coprime nonzero integral ideals $a,b$ with $xb=a$. Then $a\subseteq bB$, and $a+b=A$ gives $bB=B$. Each prime factor $P_i$ of $b$ therefore satisfies $P_iB=B$. Finiteness of the class group gives torsion, so $P_i^{h_i}=t_iA$ for some $h_i\ge1$ and $t_i\ne0$. Extension makes each $t_i$ a unit in $B$. If $b=\prod P_i^{e_i}$, choose $k_i$ with $h_i k_i\ge e_i$ and put $s=\prod t_i^{k_i}$. Then $s\in S\cap b$ and $sx\in a\subseteq A$. For $x=0$, use $0/1$. Thus every element of $B$ has a fraction representation. The common embedding in $E$ gives the localization equality condition; images of $S$ are units by definition. The torsion class group of the arithmetic base is the hypothesis that supplies the principal denominator powers.

## Depends on

- [Integral closure of ℤ in a field and the ring of integers of a number field](../ring-of-integers.md)
- [Localization property of a commutative algebra](../../../../RingTheory/ideals-and-constructions/localization-of-ideals-and-submodules/localization-structure-and-quotients/localization-property.md)

## Proof depends on

- [The ring of integers of a number field is a Dedekind domain](../ring-of-integers-dedekind.md)
- [The class group of a number field is finite](../class-group-finite.md)
- [Finite groups are torsion groups](../../../../GroupTheory/periodic-and-locally-finite-groups/finiteness-conditions-in-periodic-groups/finite-groups-are-torsion.md)
- [Torsion classes give principal positive ideal powers](../../../../RingTheory/dedekind-domains/prime-factorization-of-fractional-ideals/principal-powers-and-coprime-fractions/torsion-class-group-principal-positive-power.md)
- [Coprime ideal numerator and denominator of a fraction](../../../../RingTheory/dedekind-domains/prime-factorization-of-fractional-ideals/principal-powers-and-coprime-fractions/coprime-fractional-ideal-numerator-denominator.md)
- [Extension of ideals preserves products](../../../../RingTheory/ideals-and-constructions/localization-of-ideals-and-submodules/localization-structure-and-quotients/extension-of-ideal-products.md)
- [A principal ideal is the unit ideal exactly when its generator is a unit](../../../../RingTheory/dedekind-domains/prime-factorization-of-fractional-ideals/principal-powers-and-coprime-fractions/principal-unit-ideal-criterion.md)
- [Unique factorisation of ideals in a Dedekind domain](../../../../RingTheory/dedekind-domains/ideal-unique-factorization.md)

## Sources

- Mathlib 4 at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [checked source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/NumberField/ClassNumber.lean#L59), NumberField.RingOfIntegers.instFintypeClassGroup; the complete finite-class-group implementation is a proof input, and the arithmetic-overring argument is the displayed derivation.
- ATLAS, checked public graph parent d0ef913973af8ea8db64159cd03e710a07859893 — [checked source](https://github.com/facebookresearch/atlas-lean/blob/d0ef913973af8ea8db64159cd03e710a07859893/MathlibExt/RingTheory/DedekindDomain/FactorizationEquiv.lean#L178), FractionalIdeal.factorizationMulEquiv, reused for the coprime numerator/denominator input; no literal named overring-theorem locator is asserted.
