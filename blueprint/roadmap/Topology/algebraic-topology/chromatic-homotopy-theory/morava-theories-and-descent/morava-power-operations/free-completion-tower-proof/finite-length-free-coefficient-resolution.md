# Coefficient modules admit finite-length free graded resolutions

Let R be a complete regular Noetherian local ring of dimension h and A=R[u,u^(-1)] with |u|=2. Every graded A-module N has an exact resolution 0→P_h→...→P_0→N→0 by free graded A-modules. Each P_i may have an arbitrary homogeneous basis set; no finite-rank bound is asserted. The degree-zero ring R has global dimension h, whereas the ungraded Laurent ring need not have global dimension h.

## Proof sketch

Use the periodic graded-module equivalence to separate the two parity components into ordinary R-modules. Regular-local global dimension gives a projective resolution of each component of length at most h. Arbitrary projective R-modules over a local ring are free by Kaplansky, not merely the finite flat-module theorem. Extend these two free resolutions by the periodic unit and combine them as a graded A-resolution. The Stacks global-dimension argument explicitly passes from finite/cyclic modules to all modules by well-ordered extensions; it does not infer a finite free basis for arbitrary N.

## Depends on

- [periodic graded module reconstruction](../../../../../../Algebra/modules/graded-module-constructions/periodic-graded-module-reconstruction.md)
- [graded module over commutative base](../../../../../../Algebra/modules/graded-module-constructions/graded-module-over-commutative-base.md)

## Expansion

Regular-local global-dimension upper bound and arbitrary-projective local freeness with their exact all-module proofs. The full source arguments are checked and their scope distinguished from finite native freeness; generic support leaves still need admission/decomposition. No finite-length versus finite-rank substitution.

## Sources

- The Stacks Project, Regular rings and global dimension. — [checked edition](https://stacks.math.columbia.edu/tag/00OC), Proposition10.110.5 and preceding Proposition10.110.1 (065U), regular-local global dimension; Lemma10.109.12 (065T) and10.109.11 (0D1U) give the all-module passage.
- The Stacks Project, Projective modules over a local ring. — [checked edition](https://stacks.math.columbia.edu/tag/058Z), Theorem10.85.4 and proof through Lemmas10.85.1–3; countable-projective decomposition10.84.5 (058Y), constructed in10.84.4 (058X).
