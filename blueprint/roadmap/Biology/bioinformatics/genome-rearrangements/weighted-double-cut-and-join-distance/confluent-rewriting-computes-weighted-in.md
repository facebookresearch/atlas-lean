# Confluent rewriting systems compute weighted inversion distance

Let `S` be a finite set
of rearrangements of `n` positions, closed under inverses, that generates the group
`G = Subgroup.closure S`, with positive weights `ω : S → ℝ`, and let `prec` be a strict total
order on `S`. Compare words over `S` by the weighted lexicographic order `WeightedLexGT ω prec`:
by total weight, and words of equal weight by `prec` at the first position where they differ.

1. This order is a reduction order: a strict total order on words, compatible with
   concatenation (`u > v` implies `a u b > a v b`), and well-founded. So every rewriting system
   whose rules `l → r` satisfy `l > r` terminates.
2. A terminating rewriting system is confluent if and only if the two words of each of its
   critical pairs have a common reduct; the critical pairs come from a nonempty suffix of a left
   side that is a prefix of another left side, and from a left side inside another.
3. Let `E` be a finite set of relations that presents `G` as a monoid on `S`: two words are
   equivalent modulo `E` exactly when their products, composed from left to right, are equal.
   A run of Knuth–Bendix completion is a sequence of steps, each of which takes a critical pair
   whose two words have no common reduct and adds a rule between reducts of those words,
   oriented by the order (`KnuthBendixStep`; no rule is removed or simplified). A run that
   starts from the relations of `E` oriented by the order and stops, as no step applies,
   yields a finite, confluent, terminating rewriting system `R`. For each `g` in `G`,
   every word with product `g` reduces by `R` to one irreducible word with product `g`, which is
   less than every other word with product `g`; its total weight is the weighted length of `g`,
   which is the least total weight of a word with product `g`. So for genomes `π₁` and `π₂`,
   rewriting a word with product `π₂ π₁⁻¹` (`π₁⁻¹ * π₂` in Mathlib's convention) by `R` until
   it is irreducible gives a word with that product and least total weight, the weighted
   distance from `π₁` to `π₂`.

## Sources

- S. Bhatia, A. Egri-Nagy, S. Serdoz, C. E. Praeger, V. Gebhardt and A. Francis, "A path-deformation framework for determining weighted genome rearrangement distance", arXiv:2008.05560 (2020), Definition 2.1 and Section 5 (Definitions 5.1–5.5, Proposition 5.4, Theorem 5.6), which the statement here corrects in two points: their Definition 5.5 omits the critical pairs of a left side lying strictly inside another, with letters on both sides, without which their Theorem 5.6 fails; and the relators of a group presentation are completed together with `s s⁻¹ = 1` for each letter `s`, so that the relations present `G` as a monoid on `S`.
- R. V. Book and F. Otto, *String-Rewriting Systems*, Springer, 1993, §2.3 "Testing for Local Confluence", pp. 50–52, and §2.4 "The Knuth–Bendix Completion Procedure", pp. 52–57.
