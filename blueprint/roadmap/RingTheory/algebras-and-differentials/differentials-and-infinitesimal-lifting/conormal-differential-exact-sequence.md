# The conormal differential exact sequence

For ordinary commutative R→P and a surjective P→B with kernel I, the sequence $I/I²→B⊗_P Ω_{P/R}→Ω_{B/R}→0$ is right exact. The first map sends the class of f∈I to 1⊗df.

## Proof sketch

The native map factors the universal derivation of the kernel through I/I². The checked range/kernel theorem proves exactness at B⊗Ω, and the checked surjectivity theorem supplies exactness at Ω. This reuses the actual library definitions and proofs, with the conormal B-module structure induced by P→B.

## Depends on

- [Module of Kähler differentials](module-of-kahler-differentials.md)

## Sources

- The mathlib Community, mathlib4 at fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Kaehler/Basic.lean), kerCotangentToTensor lines788–814; exact_kerCotangentToTensor_mapBaseChange lines864–867; mapBaseChange_surjective lines869–875.
- The Stacks Project, fixed revision a04446e (28 July 2026), Commutative Algebra — [source edition](https://github.com/stacks/stacks-project/blob/a04446e/algebra.tex), lemma-differential-seq.
