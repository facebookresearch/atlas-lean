# Optimal RC complete sequences of odd order

Let `α` be a nonempty finite alphabet and
`c : α → α` an involution that fixes no letter. For every natural number `m` there is a
reverse-complement-complete sequence of order `2 * m + 1` with `t` windows, where
`2 * t = |α| ^ (2 * m + 1)`; by `card_pow_add_card_palindromes_le` no RC complete sequence of
that order is shorter, and by `two_mul_eq_card_pow_iff` its windows and the windows of its
reverse complement are pairwise distinct and together are all the words of length `2 * m + 1`.

## Sources

- Orenstein and Shamir (2013), doi:10.1093/bioinformatics/btt230, Section 3.2, Theorem 2 (Algorithm 1, Lemmas 1–3, Corollary 1).
