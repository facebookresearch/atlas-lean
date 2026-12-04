---
declaration: def
---

# A cofinite ultrafilter on an infinite set

An ultrafilter on a set is a proper maximal filter of subsets. For an infinite set $I$, fix an ultrafilter $\mathcal U_I$ extending the cofinite filter. It contains every cofinite subset of $I$, and contains no finite subset. This choice is made once for the subsequent constructions.

## Construction

The cofinite filter is proper on an infinite set. Extend it to an ultrafilter by the ultrafilter lemma. A finite set cannot belong to the extension, since its cofinite complement does. The verified library constructor performs this choice on the same infinite index set.

## Sources

- The mathlib community, mathlib4 at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Filter/Ultrafilter/Basic.lean#L93), Filter.hyperfilter and hyperfilter_le_cofinite, lines93–123; the constructor uses Ultrafilter.of in Defs, lines291–306, and cofinite_neBot in Cofinite, lines57–58.
