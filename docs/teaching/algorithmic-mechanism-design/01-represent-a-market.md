# Week 1. Represent one bidder

**Status:** library theorems; all exercises checked in [`lean/Markets.lean`](lean/Markets.lean).

**Objectives.** Distinguish a finite set of goods from a finite type space. Count the entries of an explicit valuation table. Decode a single-minded report into its table, and say exactly when two reports give the same table. Say what can and cannot be encoded as a finite bit string.

**Prerequisite declarations.** `Finset.powerset`, `Finset.card_powerset`, `Fintype.card_finset`.

**Reading.** AGT §11.1, §11.5.1 and Exercise 11.2.

## Lesson

Goods form a finite type `α`; a bundle is a `Finset α`. An explicit table lists one value per bundle, `2^|α|` entries, `2^|α| − 1` of them for nonempty bundles. A single-minded bidder writes down one nonempty request `T` and one number `v`: its value at `A` is `v` if `T ⊆ A` and `0` otherwise. That description is `|α|` membership bits and a scalar, not `2^|α|` entries.

With at least one good, fix a singleton request and vary the real scalar. This gives uncountably many reports, so no injective encoding of all reports into finite bit strings exists. With zero goods there is one table entry (the empty award), but no report with a nonempty request. Complexity statements therefore fix an encoding, such as binary rational inputs, or count oracle operations.

**Library results.**

- `MathlibExt.GameTheory.MechanismDesign.SingleMinded.value`: the table of a type `(T, v)`.
- `MathlibExt.GameTheory.MechanismDesign.BundleRepresentation.card_nonempty_bundles`: `2^|α| − 1` nonempty bundles.
- `MathlibExt.GameTheory.MechanismDesign.BundleRepresentation.bundleBits`, `MathlibExt.GameTheory.MechanismDesign.BundleRepresentation.bitsBundle`, `MathlibExt.GameTheory.MechanismDesign.BundleRepresentation.value_eq_ofBits`: for award `A`, the entry is `v` if `A` contains the entire decoded request and `0` otherwise, including when `v` is negative.
- `MathlibExt.GameTheory.MechanismDesign.SingleMinded.value_eq_value_iff`: two reports give the same table iff both values are zero, or requests and values coincide.
- `MathlibExt.GameTheory.MechanismDesign.BundleRepresentation.not_countable_types`, `MathlibExt.GameTheory.MechanismDesign.BundleRepresentation.not_exists_injective_list_bool`: if at least one good exists and the scalar domain is uncountable, the report space is uncountable and has no injective finite binary code.

## Exercises

**1.1 (compute).** On goods `{a, b, c}`, decode the report "`{a, c}` worth `9`": list its satisfying bundles, its value at `{a, b, c}` and at `{a, b}`, the size of the explicit table and of the succinct code.

*Solution.* The satisfying bundles are `{a, c}` and `{a, b, c}`; the value is `9` at `{a, b, c}` and `0` at `{a, b}`. The table has `2³ = 8` entries, `7` nonempty; the code is the bits `(1, 0, 1)` and the scalar `9`. Checked: `ex1_1_supersets`, `ex1_1_table`, `ex1_1_sizes`.

**1.2 (prove).** Two different nonempty requests at the same nonzero value induce different tables. Find a test bundle separating `{a}` from `{a, b}` at value `9`.

*Solution.* By `value_eq_value_iff`, equal tables force both values zero or equal requests; neither holds. The bundle `{a}` separates them: `9` against `0`. Checked: `ex1_2_distinct_tables`, `ex1_2_test_bundle`.

**1.3 (refute).** Show that the separation fails at value zero, and that real scalars admit no lossless finite binary code even with one good.

*Solution.* At value `0` every request has the zero table, so `{a}` and `{b, c}` coincide. `not_exists_injective_list_bool` applies to one good and real scalars. Checked: `ex1_3_zero_value`, `ex1_3_no_finite_code`.

Next: [week 2](02-feasibility-and-benchmarks.md).
