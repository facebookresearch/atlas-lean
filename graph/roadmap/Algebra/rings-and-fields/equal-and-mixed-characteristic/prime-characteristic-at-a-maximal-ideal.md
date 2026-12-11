# A prime quotient characteristic can be detected at a maximal ideal

Let $R$ be a commutative ring with identity. Fix a prime $p$. There is a proper ideal $I$ with $\operatorname{char}(R/I)=p$ if and only if there is a maximal ideal $\mathfrak m$ with $\operatorname{char}(R/\mathfrak m)=p$. In the second condition the quotient is a residue field. Both conditions concern exactly the prescribed prime; the characteristic of $R$ itself is unrestricted.

## Related results

- [Characteristic of the residue field of a local ring](../../../RingTheory/local-rings/local-rings-and-residue-fields/char-p-residue-field-of-nat-cast-mem-max.md)

## Sources

- The Stacks Project, *Commutative Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Tag 00BN](https://stacks.math.columbia.edu/tag/00BN), existence of a maximal ideal in a nonzero ring, applied to a proper quotient.
- The Stacks Project, *Commutative Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Tag 00BS](https://stacks.math.columbia.edu/tag/00BS), the characterization of maximal ideals by field quotients.
- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), Chapter 1, “The characteristic of a field,” pp. 8–9, Cases 1 and 2, for the characteristic of a field and its prime subfield. The field argument, not the narrower terminology for general rings in §1.4, is intended.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MixedCharZero.reduce_to_maximal_ideal](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/CharP/MixedCharZero.lean#L117 "MixedCharZero.reduce_to_maximal_ideal").
