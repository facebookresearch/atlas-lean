# Lemma 4.7

**Lemma 4.7** (Chapter 4): for a non-empty almost-complete tree, the
height is `⌊log₂ |t|⌋ + 1`, i.e. the book's `⌈log₂ (|t| + 1)⌉`. Proved
from the two-sided numNodes bounds `2 ^ (h - 1) ≤ |t|`
(`acomplete_size_sharp`) and `|t| + 1 ≤ 2 ^ h` (`numNodes_add_one_le_pow_height`),
via `Nat.log2_eq_iff`.
