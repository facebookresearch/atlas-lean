# Minimal absent words and maximal repeats

Let `S` be a finite string over a finite,
linearly ordered alphabet `σ` (the order serves only the suffix array and the Burrows–Wheeler
transform). Positions are zero-based, and a word `α` occurs at `p` when
`p ≤ |S|` and `α` is a prefix of `S` with its first `p` letters removed. The left character of an
occurrence at `p` is `S[p - 1]`, or a virtual start character `#` when `p = 0`, and its right
character is `S[p + |α|]`, or a virtual end character `†` when `p + |α| = |S|`; both lie outside
`σ`. Let `L_α` and `R_α` be the sets of left and right characters of the occurrences of `α`, and
`E_α` the set of their pairs, the enclosing pairs. A minimal absent word of `S` is a word `γ` with
`|γ| ≥ 3` and `IsMinimalAbsent S γ`. Then:

1. a word `γ` with `|γ| ≥ 3` satisfies `IsMinimalAbsent S γ` exactly when `γ` does not occur in `S`
   while `γ` without its first letter and `γ` without its last letter do;
2. (Theorem 1) if `lαr`, with letters `l` and `r`, is a minimal absent word, then `α` is a maximal
   repeat of `S`;
3. (Theorem 2) if `α` is nonempty and the letters `l` and `r` lie in `L_α` and `R_α`, then `lαr`
   is a minimal absent word exactly when `(l, r)` is not in `E_α`;
4. for letters `a ≠ b`, in the string `ab` the empty word `ε` has `b ∈ L_ε`, `a ∈ R_ε` and
   `(b, a) ∉ E_ε`, yet `ba` is not a minimal absent word of `ab`;
5. `S` has at most `|S|` maximal repeats and at most `|S| |σ|²` minimal absent words;
6. the path labels of the left-diverse internal nodes of the suffix tree of `S`, in the sense of
   `IsLeftDiverseInternalLabel` (an internal node is a node with a child, the root included), are
   exactly the maximal repeats of `S` with each letter `c` written `some c`; and the empty word,
   the label of the root, is a maximal repeat of `S` whenever `S` is nonempty;
7. `α` is a maximal repeat of `S` exactly when, in the suffix array of `S` with the sentinel `⊥`
   appended (the rows are the suffixes of that text in suffix-array order), some rows `k` and
   `k + 1` with `k < |S|` have LCP-array entry `|α|` and row `k + 1` starts with `α`, and two rows
   that start with `α` have different symbols in the Burrows–Wheeler transform of `S`;
8. for letters `l` and `r`: `l ∈ L_α` exactly when some row that starts with `α` has the
   Burrows–Wheeler symbol `l`; `r ∈ R_α` exactly when some row starts with `αr`; and
   `(l, r) ∈ E_α` exactly when some row that starts with `αr` has the Burrows–Wheeler symbol `l`;
9. the minimal absent words of `S` are exactly the words `lαr` with `α` a nonempty maximal repeat,
   letters `l ∈ L_α` and `r ∈ R_α`, and `(l, r)` not in `E_α`.

## Sources

- A. J. Pinho, P. J. S. G. Ferreira, S. P. Garcia and J. M. O. S. Rodrigues, *On finding minimal absent words*, BMC Bioinformatics 10 (2009), 137, Definitions 1–6, Theorems 1–2 and the subsections "Suffix trees" and "Suffix arrays", <https://doi.org/10.1186/1471-2105-10-137>.
