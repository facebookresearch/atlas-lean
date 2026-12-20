# Becher–Cortés extension with the petals spliced at chosen heads

Let `α` be a finite
nonempty alphabet with `k = Fintype.card α` symbols, let `m ≥ 0`, and let `v` be a de Bruijn
sequence of order `m + 1` over `α`, read circularly, with its `k ^ (m + 1)` positions cut into the
`k ^ m` blocks of `k` consecutive positions `j k, …, j k + k - 1`. Let `g` be a bijection from the
blocks onto the words of length `m` over `α`, and for each block `j` let `p j` be a position of
that block such that `g j` is the head of the edge of `v` at `p j`: the `m` symbols of `v` at the
positions `p j + 1, …, p j + m`, read circularly. Then there are a de Bruijn sequence `w` of order
`m + 1` over `Option α`, the alphabet `α` enlarged by the new symbol `none`, and for each block `j`
a list `D j` of words of length `m + 1` over `Option α`, such that
* `v`, with each symbol `a` written `some a`, is a subsequence of `w`;
* every `m + 2k` cyclically consecutive symbols of `w` contain `none`;
* each `D j` is a nonempty closed walk at the word `g j` in the de Bruijn graph: each of its words
  contains `none`, each word after the first begins with the last `m` symbols of the word before
  it, its first word begins with `g j` and its last word ends with `g j`, symbols written
  `some a`; and
* the circular sequence of the words of length `m + 1` of `w` (its edges, one at each position, read
  circularly) is, up to rotation, the sequence of the edges of `v`, symbols written `some a`, with
  the walk `D j` inserted right after the edge at position `p j`, for each block `j`.

## Sources

- V. Becher and L. Cortés, "Extending de Bruijn sequences to larger alphabets", *Information Processing Letters* 168 (2021), 106085; arXiv:1907.00056v2, Section 2, Definitions 1-6, Lemma 1 and the proof of Theorem 1.
