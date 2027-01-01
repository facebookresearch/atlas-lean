# Zeros of polynomials

Location, counting and multiplicity of the zeros of polynomials: real-rootedness, stability, interlacing, root bounds and Sturm sequences.

- [Subspace polynomials over finite fields](subspace-polynomials-over-finite-fields/README.md)
- [L1 norm and root bounds for polynomials](l1-norm-and-root-bounds-for-polynomials/README.md)
- [Parity-change bound on real zeros](parity-change-bound-on-real-zeros/README.md)
- [Real roots of cubics](real-roots-of-cubics/README.md)
- [Real zero polynomials and amalgamation](real-zero-polynomials-and-amalgamation/README.md)
- [Real zeros of Laguerre-type expressions](real-zeros-of-laguerre-type-expressions/README.md)
- [Real-rooted polynomials](real-rooted-polynomials/README.md)
- [Descartes' rule of signs](descartes-rule-of-signs/README.md)
- [Interlacing families of polynomials](interlacing-families-of-polynomials/README.md)
- [Stable polynomials](stable-polynomials/README.md)
- [Modulus comparison after reflecting roots across the real axis](modulus-after-reflecting-polynomial-roots.md)
- [Sturm's theorem](sturm-s-theorem/README.md)
- [Taylor expansion and double roots](taylor-expansion-and-double-roots/README.md)
- [Zeros of positive semidefinite ternary forms](zeros-of-positive-semidefinite-ternary-forms/README.md)
- [How many roots can a trinomial have over a finite field?](trinomial-root-counts-over-finite-fields/README.md)
- [The multiset of polynomial roots in the coefficient domain](polynomial-root-multiset.md)
- [A polynomial over an integral domain has at most as many roots as its degree](card-roots-le-degree.md)
- [Number of roots of a split polynomial](number-of-roots-of-a-split-polynomial.md)
- [Polynomials splitting into linear factors](polynomials-splitting-into-linear-factors/README.md)
- [Auerbach's problem on zero sets of real polynomials](auerbach-polynomial-zero-set-separates-i.md)
- [Descent of a unique common root](mem-range-of-unique-common-root.md)
- [Number of positive roots of a real quadratic](ncard-set-of-pos-quadratic-eq-zero.md)
- [Two positive roots of a real quadratic](set-of-pos-quadratic-eq-zero-eq-pair.md)
- [A double positive root of a real quadratic](set-of-pos-quadratic-eq-zero-eq-singleto.md)
- [Roots of a weighted bivariate polynomial lie near prescribed branches](exists-branch-near-root.md)
- [Irreducibility in degrees two and three](irreducibility-in-degrees-two-and-three/README.md)
- [Rolle’s bound on real polynomial roots](rolle-s-bound-on-real-polynomial-roots/README.md)

Changing coefficients may identify distinct roots. Over an integral domain, when the image polynomial is nonzero, the number of roots with a common image is at most the multiplicity at that image. The distinctions between inequalities, equalities and multiset inclusions are given by these pinned results.

- [If the image polynomial is nonzero, the number of roots with the same image is at most its multiplicity](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Roots.lean#L947 "Polynomial.count_map_roots")
- [Under an injective map of domains, filtering roots to the image recovers the original root multiset](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Roots.lean#L996 "Polynomial.filter_roots_map_range_eq_map_roots")
- [For a map of domains, mapped roots are contained in the target root multiset when the image polynomial is nonzero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Roots.lean#L967 "Polynomial.map_roots_le")
- [A coefficient map cannot decrease multiplicity if the image polynomial is nonzero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Roots.lean#L933 "Polynomial.le_rootMultiplicity_map")
- [An injective coefficient map preserves multiplicity at each original point](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Roots.lean#L939 "Polynomial.eq_rootMultiplicity_map")
- [For a map of domains, a full source root count gives equality after mapping coefficients when the image polynomial is nonzero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Roots.lean#L1025 "Polynomial.roots_map_of_map_ne_zero_of_card_eq_natDegree")

Related polynomial facts: [splitting and root count](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Splits.lean#L379 "Polynomial.splits_iff_card_roots"), [multiplicity under scaling](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/ScaleRoots.lean#L336 "Polynomial.rootMultiplicity_scaleRoots"), [lifting coefficients](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Lifts.lean#L72 "Polynomial.lifts_iff_coeff_lifts").
