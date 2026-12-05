# A localization that kills a quotient kills all supported spectral modules

For a connective commutative ring spectrum R, an eventually connective localization A of
R and a finitely generated ideal I in pi_0(R), if (pi_0(R)/I)⊗_R A=0, then M⊗_R A=0 for
every module M whose homotopy groups are I-power torsion.

## Proof sketch

Free resolutions put all modules from pi_0(R)/I in the tensor kernel; extensions give
the same for powers I^k. A discrete I-power-torsion module is the union of its
annihilator-by-I^k submodules. Finite Postnikov pieces are then in the kernel, and
eventual connectivity of A makes the kernel closed under the increasing-connectivity
Postnikov limits needed for arbitrary M.

## Depends on

- [Module spectra over a ring spectrum](../../../../Topology/algebraic-topology/stable-homotopy-theory/stable-structure/stable-limits-and-exactness/module-spectra.md)
- [Compact localization of a commutative algebra object](../quasi-affine-algebras/compact-localization-of-commutative-algebra.md)
- [Connective quasi-coherent complex in spectral geometry](../spectral-modules-and-quasi-coherent-sheaves/connective-spectral-quasi-coherent-complex.md)

## Sources

- Bhargav Bhatt and Daniel Halpern-Leistner, Tannaka duality revisited, Advances in Mathematics (2017), DOI 10.1016/j.aim.2016.08.040; author arXiv 1507.01925v1 — [checked edition](https://arxiv.org/pdf/1507.01925v1), Lemma 5.6 and complete free-resolution/Postnikov proof.
