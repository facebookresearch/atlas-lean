# Semiprimary rings and Jacobson radicals

For a semiprimary ring, it is the quotient by the Jacobson radical that must be semisimple. The radical itself need only be nilpotent. For a module, the word *radical* denotes a submodule, whereas its *annihilator* is an ideal of scalars. The articles below distinguish the statements about these two objects.

## Rings and their radical quotients

- [Semiprimary ring](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Jacobson/Semiprimary.lean#L59 "IsSemiprimaryRing")
- [The Jacobson radical of a semisimple ring is zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Jacobson/Semiprimary.lean#L39 "IsSemisimpleRing.jacobson_eq_bot")

- [A left inverse test for the radical of a left ideal](left-inverse-test-for-the-radical-of-a-left-ideal.md)
- [The quotient by the Jacobson radical has zero radical](zero-radical-of-the-radical-quotient.md)

## Radicals of modules

- [The module radical of a simple module is zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Jacobson/Semiprimary.lean#L29 "IsSimpleModule.jacobson_eq_bot")
- [The module radical of a semisimple module is zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Jacobson/Semiprimary.lean#L32 "IsSemisimpleModule.jacobson_eq_bot")

## Kernels and annihilators

- [Maps to a semisimple module kill the source module radical](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Jacobson/Semiprimary.lean#L42 "IsSemisimpleModule.jacobson_le_ker")
- [The ring radical annihilates every semisimple module](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Jacobson/Semiprimary.lean#L47 "IsSemisimpleModule.jacobson_le_annihilator")

## Related articles

- [Simple module over a ring](../../../modules/simple-module.md)
- [Semisimple modules and complements](../../../modules/simple-and-semisimple-modules/complements.md)
- [Semisimplicity of the left regular module](../../../modules/simple-and-semisimple-modules/semisimple-ring.md)
- [The Jacobson radical is the intersection of the maximal left ideals](../../../../RepresentationTheory/representations-of-groups/modular-representations-of-finite-groups/jacobson-radical-as-intersection-of-maximal-left-ideals.md)
- [The radical consists of the elements annihilating every simple module](../../../../RepresentationTheory/representations-of-groups/modular-representations-of-finite-groups/radical-annihilates-all-simple-modules.md)
- [Units characterization of the Jacobson radical of a commutative ring](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/jacobson-radical-unit-characterization.md)
- [Nakayama's lemma for finitely generated submodules](../../../../RingTheory/local-rings/nakayama-lemma.md)
- [Nakayama’s lemma and finite modules](../../../../RingTheory/modules/nakayama-and-finite-modules/README.md)
- [Jacobson radical of a commutative ring](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/jacobson-radical.md)

## Sources

- Øyvind Solberg, [*Lecture Notes for MA3203 Ring Theory*](https://www.math.ntnu.no/emner/MA3203/2018v/lecture-notes-all.pdf), spring 2018, PDF of 20 April 2018, Theorem 16, pp. 25–26, for the radical of a semisimple ring; Definition 5.4 and Note 5.5, p. 27, for the module and regular-module radicals.
- Peter Webb, [*A Course in Finite Group Representation Theory*](https://www-users.cse.umn.edu/~webb/RepBook/RepBookLatex.pdf), author’s version of 23 February 2016, Proposition 6.3.2(1)–(2), p. 91, for membership in the ring radical via all simple left modules and for two-sidedness.
