# Lopsided triangle counting and detection with saving $D^{0.063}$

On the restricted word RAM, there are separate deterministic programs for counting and detection at all requested pairs, with one common slope and one common time constant, such that for every thin lopsided input with 0–1 entries, $U=1$, $1\le D$ and $D^{18}\le N$, each program runs in $O(|W|D^{0.437}+N^2/D^{0.063})$ time at every admissible word width.

## Remarks

The source is an unrefereed preprint; a Lean formalization states these results (cited at 11b6c7e3), but its build has not been independently checked here.

## Depends on

- [The restricted integer word RAM](../machine-and-inputs/restricted-integer-word-ram.md)
- [Thin products and query semantics](../machine-and-inputs/thin-matrix-query-model.md)

## Proof depends on

- [Offline thin-product bound](thin-product-sparse-entry-time.md)

## Proof outline

Formalize the encoding, box counts and entry-recovery cost; verify uniformity of the program and of its constants over the allowed matrix dimensions.

## Sources

- Josh Alman and Virginia Vassilevska Williams, [*Truly Subquadratic 3SUM and Truly Subcubic APSP via Triangles in Sparse Lopsided Graphs*](https://arxiv.org/abs/2610.06783v1), arXiv:2610.06783v1 (2026), Corollary 16 (Section 3.1).
- Lean formalization, anthropics/formal-math at commit `11b6c7e3c927df2658f513b6b68ea7f8929c62c5`, statement `Items.Corollary_16`: [unfolded definitions and proposition](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/3sum-apsp/PaperStatements.lean#L3845-L3876) (`3sum-apsp/PaperStatements.lean`, L3845–L3876); [ThreeSumApsp.wordRam_corollary_16](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/3sum-apsp/Challenge/PaperStatements.lean#L168-L170) (`3sum-apsp/Challenge/PaperStatements.lean`, L168–L170).
