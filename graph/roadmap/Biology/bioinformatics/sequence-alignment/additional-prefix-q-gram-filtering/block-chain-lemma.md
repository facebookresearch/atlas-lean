# Block-chain lemma for edit-distance neighbours

(Shimizu and Tsuda 2011.)
Let `ℓ, d, b ∈ ℕ` and let `w : Fin b → ℕ` be the widths of `b` consecutive blocks of the
positions `0, …, ℓ - 1`, so `w 0 + ⋯ + w (b - 1) = ℓ`, block `i` starting at position
`q i = w 0 + ⋯ + w (i - 1)` (blocks and positions numbered from `0`, widths `0` allowed).
Strings are lists over a type with a Boolean equality test that agrees with equality, `D(s, t)`
is their unit-cost edit distance (`editDistance`), and `s`, `t` are neighbours when
`D(s, t) ≤ d`. Patterns and matching with offsets are `Pattern` and `Pattern.Matches`, and an
offset `r ∈ ℤ` is bounded when `-⌊d / 2⌋ ≤ r ≤ ⌊d / 2⌋`.

1. (The block-chain lemma.) If `b > d` and `s`, `t` are neighbours of length `ℓ`, some pattern
   `X` of length `b - d` matches `s` with all offsets `0` and `t` with bounded offsets.
2. So, if `b > d`, for strings `S 0, …, S (n - 1)` of length `ℓ`, every pair `(i, j)` with
   `D(S i, S j) ≤ d` shares such a pattern, which matches `S i` with all offsets `0` and `S j`
   with bounded offsets.
3. (Pruning.) For lists `S 0, …, S (n - 1)`, if a pattern `X` of length `b - d` matches `S i`
   with all offsets `0` and `S j` with bounded offsets, where `i ≠ j`, then for every `k ≤ b - d`
   the pattern of the first `k` blocks of `X` and their words matches two lists `S i₁` and `S i₂`
   with `i₁ ≠ i₂`, each with bounded offsets, and some `S i₀` with all offsets `0`: pruning the
   patterns matched by fewer than two lists, or by none with all offsets `0`, loses no such
   pair.
4. (Banded verification.) For lists `s`, `t` with `|s| = ℓ`, the banded edit distance
   `bandedEditDistance s t d`, which fills the diagonal band of width `2 d + 1` of the
   edit-distance table, returns `min(D(s, t), d + 1)` with exactly `(ℓ + 1)(2 d + 1)` operations,
   so its value is at most `d` exactly when `D(s, t) ≤ d`; and `(ℓ + 1)(2 d + 1) ≤ 6 d ℓ` when
   `d ≥ 1` and `ℓ ≥ 1`.
5. (Canonical matches.) If `b > d` and `s`, `t` are neighbours of length `ℓ`, exactly one pair
   `(y, p)` with `y : Fin (b - d) → Fin b` and `p : Fin (b - d) → ℤ` is their canonical match
   (`IsCanonicalMatch`). For all lists `s`, `t` and all such `y`, `p`, the check
   `canonicalCheck` charges at most `b + (d + 1)(b + ℓ)` operations, and when `(y, p)` is a match
   of `s` and `t` (as in `IsCanonicalMatch`) it returns `true` exactly when `(y, p)` is
   canonical; and `b + (d + 1)(b + ℓ) ≤ 5 d ℓ` when every block has positive width and `d ≥ 1`.
6. (Affine gap costs.) Let `A` be an alignment of lists `s`, `t` of length `ℓ`, and `γo, γe ∈ ℝ`.
   Let `g` and `g'` be the numbers of columns of `A` that pair a gap with a letter and a letter
   with a gap, `gₑ` its number of gap columns (`gapColumns`), `gₒ` its number of gap openings
   (`gapOpenings`) and `f` its number of columns pairing two different letters. Then `g = g'`,
   `gₑ = 2 g`, and `gₒ ≥ 2` when `g > 0`. If `γo ≥ 0` and the affine gap cost
   `affineCost γo γe A = f + gₒ γo + gₑ γe` is at most `d`, then
   `2 g γe ≤ d - 2 γo` when `g > 0`. If moreover `γe ≥ 1` and `b > d`, some pattern of length
   `b - d` matches `s` with all offsets `0` and `t` with offsets `p` such that
   `|p m| ≤ max(0, ⌊(d - 2 γo) / (2 γe)⌋)` for every `m`, and `p = 0` when `g = 0`.

## Sources

- K. Shimizu and K. Tsuda, *SlideSort: all pairs similarity search for short reads*, Bioinformatics 27(4) (2011), 464–470, Section 2 (Theorem 1), Sections 2.1–2.2 and Section 2.3 (Eq. (3), which the source states without the conditions `γo ≥ 0` and `γe ≥ 1`).
