# Cyclic predecessor and successor laws in suffix-array order

For a nonempty text, `varphi`
maps each suffix-array row to the preceding row, wrapping the first row to the last. It
permutes the text positions; its inverse advances one row and wraps the last row
to the first. For `sp ≤ ep < s.length`, its first `ep - sp + 1` iterates from
row `ep` enumerate rows `ep, ep - 1, …, sp`.

The source's one-based positions and ranks are represented here by zero-based
natural numbers below `s.length`. Nonemptiness ensures that the first and last
rows exist; the suffix array contains exactly the nonempty suffixes.

## Sources

- Travis Gagie, Gonzalo Navarro, Nicola Prezza, *Fully Functional Suffix Trees and Optimal Text Searching in BWT-Runs Bounded Space*, JACM 67(1) (2020), SODA (2018), arXiv:1809.02792.
